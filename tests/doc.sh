#!/bin/sh
# SPDX-License-Identifier: GPL-3.0-or-later
# starnite doc (section 19.5): the pages of tests/doc/app.stn and the modules it imports (one of
# them imports another, from a directory of its own) are the
# reviewed ones of tests/doc/expected; a second run writes no file again; and a doc comment whose
# example is wrong stops the run before anything is written, unless --no-test is given.
here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
starnite=${STARNITE:-"$root/_build/default/compiler/main.exe"}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
fail=0; pass=0
ok() { pass=$((pass + 1)); }
bad() { echo "FAIL doc/$*"; fail=$((fail + 1)); }
cd "$here/doc" || exit 1

"$starnite" doc app.stn -o "$tmp/out" > "$tmp/log" 2>&1; st=$?
if [ $st = 0 ] && diff -r expected "$tmp/out" > "$tmp/diff" 2>&1; then ok
else bad "the pages differ from tests/doc/expected (status $st)"; head -20 "$tmp/log" "$tmp/diff"; fi

# a second run finds every file as it would write it
ls -l --time-style=full-iso "$tmp/out" > "$tmp/before"
sleep 1
"$starnite" doc app.stn -o "$tmp/out" > "$tmp/log" 2>&1; st=$?
ls -l --time-style=full-iso "$tmp/out" > "$tmp/after"
if [ $st = 0 ] && cmp -s "$tmp/before" "$tmp/after"; then ok; else bad "a second run wrote files again"; fi

# --all lists what is not exported
"$starnite" doc app.stn -o "$tmp/all" --all > "$tmp/log" 2>&1; st=$?
if [ $st = 0 ] && grep -q 'id="fn.helper"' "$tmp/all/geometry.vec.html" && ! grep -q 'id="fn.helper"' "$tmp/out/geometry.vec.html"; then ok
else bad "--all (status $st)"; fi

# an example that is wrong
"$starnite" doc wrong.stn -o "$tmp/wrong" > "$tmp/log" 2>&1; st=$?
if [ $st = 1 ] && [ ! -e "$tmp/wrong" ] && grep -q 'FAIL doc line 6' "$tmp/log"; then ok
else bad "a wrong example: status $st"; head -5 "$tmp/log"; fi
"$starnite" doc wrong.stn -o "$tmp/wrong" --no-test > "$tmp/log" 2>&1; st=$?
if [ $st = 0 ] && [ -f "$tmp/wrong/wrong.html" ]; then ok; else bad "--no-test: status $st"; fi

# a module named index has a page of its own beside the list of modules, and a directory that
# cannot be made is an error, not a crash
printf '## Says hello.\nfn hello*() -> Str:\n    "hello"\n' > "$tmp/index.stn"
"$starnite" doc "$tmp/index.stn" -o "$tmp/idx" > "$tmp/log" 2>&1; st=$?
if [ $st = 0 ] && [ -f "$tmp/idx/index.module.html" ] && grep -q 'index.module.html#fn.hello' "$tmp/idx/index.html"; then ok
else bad "a module named index: status $st"; fi
"$starnite" doc "$tmp/index.stn" -o "$tmp/index.stn/sub" > "$tmp/log" 2>&1; st=$?
if [ $st = 1 ] && grep -q '^error:' "$tmp/log" && ! grep -q 'Fatal' "$tmp/log"; then ok; else bad "a directory under a file: status $st"; head -3 "$tmp/log"; fi

# a program that does not check is reported, and nothing is written
printf 'fn main():\n    print(nope)\n' > "$tmp/broken.stn"
"$starnite" doc "$tmp/broken.stn" -o "$tmp/broken" > "$tmp/log" 2>&1; st=$?
if [ $st = 1 ] && [ ! -e "$tmp/broken" ] && grep -q 'E0101' "$tmp/log"; then ok; else bad "a program with an error: status $st"; fi

echo "doc: $pass passed, $fail failed"
[ $fail = 0 ]
