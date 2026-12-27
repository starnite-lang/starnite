#!/bin/sh
# SPDX-License-Identifier: GPL-3.0-or-later
# starnite fmt (section 19.5).
#
# - The files of tests/fmt, written without the style, come out as their reviewed .expected copy.
# - Every program of the repository formats, and formatting it again changes nothing.
# - A formatted program whose white space is then spoilt (indentation doubled, spaces at the ends
#   of lines, empty lines repeated, CR LF line ends) formats back to the same text: the style does
#   not depend on how a file was written.
# - The programs the fuzzer makes format, and stay as they are when formatted again.
# - A formatted program does what it did: each program of tests/run, formatted, gives its golden
#   output on the reference interpreter.
# - --check lists the files that are not formatted and changes none; a file that does not parse
#   is reported and left as it is.
here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
starnite=${STARNITE:-"$root/_build/default/compiler/main.exe"}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
fail=0; pass=0
ok() { pass=$((pass + 1)); }
bad() { echo "FAIL fmt/$*"; fail=$((fail + 1)); }
jobs=${JOBS:-$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 2)}

# the reviewed cases
for f in "$here"/fmt/*.stn; do
    name=$(basename "$f" .stn)
    "$starnite" fmt - < "$f" > "$tmp/out" 2> "$tmp/err"; st=$?
    if [ $st != 0 ]; then bad "$name: status $st"; head -5 "$tmp/err"
    elif cmp -s "$tmp/out" "$here/fmt/$name.expected"; then ok
    else bad "$name: differs from $name.expected"; diff "$here/fmt/$name.expected" "$tmp/out" | head -10; fi
    # what is formatted stays as it is
    "$starnite" fmt - < "$here/fmt/$name.expected" > "$tmp/again" 2>&1
    if cmp -s "$tmp/again" "$here/fmt/$name.expected"; then ok; else bad "$name: formatting $name.expected changes it"; diff "$here/fmt/$name.expected" "$tmp/again" | head -10; fi
done

# every program of the repository; the ones that are there to fail to parse are left out
mkdir -p "$tmp/tree"
(cd "$root" && cp -r tests/run tests/unit tests/testing tests/copies tests/deep bench examples "$tmp/tree/")
"$starnite" fmt "$tmp/tree" > "$tmp/out" 2>&1; st=$?
if [ $st = 0 ]; then ok; else bad "the repository's programs: status $st"; head -10 "$tmp/out"; fi
count=$(find "$tmp/tree" -name '*.stn' | wc -l)
if [ "$count" -ge 200 ]; then ok; else bad "only $count programs were found to format"; fi
"$starnite" fmt --check "$tmp/tree" > "$tmp/out" 2>&1; st=$?
if [ $st = 0 ] && [ ! -s "$tmp/out" ]; then ok; else bad "formatting twice changes: $(head -3 "$tmp/out")"; fi

# the same programs with their white space spoilt
cp -r "$tmp/tree" "$tmp/spoilt"
find "$tmp/spoilt" -name '*.stn' | while read -r f; do
    sed -E -e 's/^( +)/\1\1/' -e 's/$/  /' "$f" | awk '{ printf "%s\r\n", $0; if ($0 ~ /^ *$/) printf "\r\n\r\n" }' > "$f.new" && mv "$f.new" "$f"
done
"$starnite" fmt "$tmp/spoilt" > "$tmp/out" 2>&1; st=$?
if [ $st = 0 ] && diff -r "$tmp/tree" "$tmp/spoilt" > "$tmp/diff" 2>&1; then ok
else bad "a program with spoilt white space does not format back (status $st)"; head -10 "$tmp/out" "$tmp/diff"; fi

# programs the fuzzer makes (section 21.2), which use what the corpus may not; one that is split
# across two files is printed as both at once, and is left out
fuzz="$root/_build/default/tests/fuzz/fuzz.exe"
if [ -x "$fuzz" ]; then
    mkdir -p "$tmp/fuzz"
    for seed in $(seq 1 80); do
        "$fuzz" --print --seed "$seed" --count 1 > "$tmp/fuzz/p$seed.stn" 2> /dev/null
        if [ "$(head -1 "$tmp/fuzz/p$seed.stn")" = "# module" ] || [ ! -s "$tmp/fuzz/p$seed.stn" ]; then rm -f "$tmp/fuzz/p$seed.stn"; fi
    done
    made=$(find "$tmp/fuzz" -name '*.stn' | wc -l)
    "$starnite" fmt "$tmp/fuzz" > "$tmp/out" 2>&1; st=$?
    "$starnite" fmt --check "$tmp/fuzz" > "$tmp/out2" 2>&1; st2=$?
    if [ "$made" -ge 20 ] && [ $st = 0 ] && [ $st2 = 0 ]; then ok
    else bad "the fuzzer's programs: $made made, status $st, then $st2"; head -5 "$tmp/out" "$tmp/out2"; fi
else bad "the fuzzer is not built (dune build)"; fi

# what the formatted programs do
cat > "$tmp/one.sh" <<'ONE'
f=$1
name=$(basename "$f" .stn)
input=/dev/null
if [ -f "$here/run/$name.stdin-dir" ]; then input=$here; fi
# from the directory above tests, as the corpus is run, so that a path a program prints is the same
(cd "$tmp/work" && "$starnite" run --interp "tests/run/$name.stn" < "$input" > "$tmp/res/$name.out" 2>&1; echo "exit $?" >> "$tmp/res/$name.out")
if cmp -s "$tmp/res/$name.out" "$here/run/$name.out"; then echo PASS > "$tmp/res/$name"
else { echo "FAIL fmt/run/$name: the formatted program does not give $name.out"; diff "$here/run/$name.out" "$tmp/res/$name.out" | head -6; } > "$tmp/res/$name"; fi
ONE
mkdir -p "$tmp/res" "$tmp/work/tests"
cp -r "$tmp/tree/run" "$tmp/work/tests/run"
export here starnite tmp
ls "$here"/run/*.stn > "$tmp/list"
xargs -P "$jobs" -n 1 sh "$tmp/one.sh" < "$tmp/list" || bad "the workers: xargs exited with status $?"
while read -r f; do
    name=$(basename "$f" .stn)
    if [ "$(cat "$tmp/res/$name" 2>/dev/null)" = PASS ]; then ok; else cat "$tmp/res/$name" 2>/dev/null || echo "FAIL fmt/run/$name: no report"; fail=$((fail + 1)); fi
done < "$tmp/list"

# --check, writing in place, and a file that is not a program
mkdir -p "$tmp/cli/sub"
cp "$here/fmt/style.stn" "$tmp/cli/sub/a.stn"
cp "$here/fmt/style.expected" "$tmp/cli/b.stn"
printf 'fn main(:\n    1\n' > "$tmp/cli/broken.stn"
cp "$tmp/cli/broken.stn" "$tmp/broken.before"
(cd "$tmp/cli" && "$starnite" fmt --check sub b.stn > "$tmp/out" 2> "$tmp/err"); st=$?
if [ $st = 1 ] && [ "$(cat "$tmp/out")" = "sub/a.stn" ] && cmp -s "$tmp/cli/sub/a.stn" "$here/fmt/style.stn"; then ok
else bad "--check: status $st, listed '$(cat "$tmp/out")'"; fi
(cd "$tmp/cli" && "$starnite" fmt . > "$tmp/out" 2> "$tmp/err"); st=$?
if [ $st = 1 ] && grep -q 'E0100' "$tmp/err" && cmp -s "$tmp/cli/broken.stn" "$tmp/broken.before" \
   && cmp -s "$tmp/cli/sub/a.stn" "$here/fmt/style.expected" && [ -z "$(find "$tmp/cli" -name '*.tmp')" ]; then ok
else bad "formatting a directory with a file that does not parse: status $st"; head -5 "$tmp/err"; fi
rm "$tmp/cli/broken.stn"
(cd "$tmp/cli" && "$starnite" fmt --check . > "$tmp/out" 2>&1); st=$?
if [ $st = 0 ] && [ ! -s "$tmp/out" ]; then ok; else bad "--check after formatting: status $st"; fi

echo "fmt: $pass passed, $fail failed"
[ $fail = 0 ]
