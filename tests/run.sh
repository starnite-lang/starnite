#!/bin/sh
# SPDX-License-Identifier: GPL-3.0-or-later
# Conformance corpus (section 21.3). Every program in tests/run runs on the reference
# interpreter, the debug C build and the release C build; all three must agree with
# each other and with the reviewed golden output (section 21.2, oracle 3). The debug
# runtime also checks that counts balance at exit (oracle 2), and both C builds check every value
# the compiler took to be unique (section 6.2).
here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
starnite=${STARNITE:-"$root/_build/default/compiler/main.exe"}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
fail=0; pass=0
# the compiler checks its own account of what is unique (section 6.2) while it runs here, and a
# release build keeps the tests that account lets it leave out
export STN_CHECK_UNIQUE=1
note() { printf '%s\n' "$*"; }

# How many programs are checked at once: one for each processor unless JOBS says otherwise. The
# runtime is compiled once for each set of flags and kept for the run (STN_RUNTIME_CACHE): it is most
# of what a small program compiles.
jobs=${JOBS:-$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 2)}
export STN_RUNTIME_CACHE=${STN_RUNTIME_CACHE:-"$tmp/runtime"}
export here root starnite tmp UPDATE
mkdir -p "$tmp/res" "$tmp/work"

# One program, on the interpreter and the debug and release C builds: its result, PASS or FAIL with
# what differed, goes to a file of its own, so that programs can be checked side by side and read
# back in order. CORPUS_C_ONLY leaves the interpreter and the golden output to another job, and
# compares the two C builds with the golden output instead (the interpreter does not depend on the C
# compiler, so the second job of the matrix need not run it again).
cat > "$tmp/one.sh" <<'ONE'
f=$1
name=$(basename "$f" .stn)
rel=${f#"$root/"}
w="$tmp/work/$name"
mkdir -p "$w"
capture() { "$@" > "$w/out" 2>&1; echo "exit $?" >> "$w/out"; cat "$w/out"; }
input=/dev/null
if [ -f "$here/run/$name.stdin-dir" ]; then input=$here; fi
golden="$here/run/$name.out"
{
    ok=1
    if [ "${CORPUS_C_ONLY:-}" = 1 ]; then ref=$golden
    else
        (cd "$root" && capture "$starnite" run --interp "$rel" < "$input") > "$w/interp"
        if [ "${UPDATE:-}" = 1 ]; then cp "$w/interp" "$golden"; fi
        ref="$w/interp"
    fi
    (cd "$root" && capture "$starnite" run "$rel" < "$input") > "$w/debug"
    # the release build also makes the tests the compiler left out for values it took to be unique
    (cd "$root" && capture "$starnite" run --release "$rel" < "$input") > "$w/release"
    for k in debug release; do
        if ! cmp -s "$ref" "$w/$k"; then
            echo "FAIL run/$name: the $k C build differs from the $( [ "$ref" = "$golden" ] && echo golden output || echo interpreter)"; diff "$ref" "$w/$k" | head -10; ok=0
        fi
    done
    if [ "${CORPUS_C_ONLY:-}" != 1 ]; then
        if [ -f "$golden" ] && ! cmp -s "$w/interp" "$golden"; then
            echo "FAIL run/$name: output differs from $name.out"; diff "$golden" "$w/interp" | head -10; ok=0
        elif [ ! -f "$golden" ]; then echo "FAIL run/$name: no golden output (run with UPDATE=1 and review)"; ok=0; fi
    fi
    [ $ok = 1 ] && echo PASS
} > "$tmp/res/$name.part" 2>&1
mv "$tmp/res/$name.part" "$tmp/res/$name"
rm -rf "$w"
ONE
# A report is moved into place only when its worker has finished: a worker that failed to start,
# or was killed part way, leaves none, and that is a failure, as is xargs failing. results reads
# back the reports of the programs listed in $1, from the directory $2, for the kind $3.
results() {
    while read -r f; do
        name=$(basename "$f" .stn); r="$2/$name"
        if [ ! -f "$r" ]; then note "FAIL $3/$name: no complete report (its worker did not finish)"; fail=$((fail + 1))
        elif [ "$(tail -1 "$r")" = PASS ]; then pass=$((pass + 1)); else cat "$r"; fail=$((fail + 1)); fi
    done < "$1"
}
dispatch() { xargs -P "$jobs" -n 1 sh "$1" < "$2" || { note "FAIL the workers: xargs exited with status $?"; fail=$((fail + 1)); }; }
ls "$here"/run/*.stn > "$tmp/list"
dispatch "$tmp/one.sh" "$tmp/list"
results "$tmp/list" "$tmp/res" run

# With CORPUS_C_ONLY, as in the second job of the matrix, nothing below depends on the C compiler or
# is the first job's to run: that is all.
if [ "${CORPUS_C_ONLY:-}" = 1 ]; then note "$pass passed, $fail failed"; [ $fail = 0 ]; exit $?; fi

# one golden test per error code: the first line says "# expect: CODE LINE:COL". The checker
# does not depend on the C compiler: CORPUS_C_ONLY leaves these to the other job.
if [ "${CORPUS_C_ONLY:-}" != 1 ]; then
cat > "$tmp/err.sh" <<'ERR'
f=$1
name=$(basename "$f" .stn)
want=$(head -1 "$f" | sed 's/^# expect: //')
got=$(cd "$root" && "$starnite" check --json "${f#"$root/"}" 2>&1 | head -1 |
      sed -n 's/.*"code":"\([^"]*\)".*"line":\([0-9]*\),"col":\([0-9]*\).*/\1 \2:\3/p')
if [ "$want" = "$got" ]; then echo PASS; else echo "FAIL errors/$name: expected '$want', got '$got'"; fi > "$tmp/eres/$name.part"
mv "$tmp/eres/$name.part" "$tmp/eres/$name"
ERR
mkdir -p "$tmp/eres"
ls "$here"/errors/*.stn > "$tmp/elist"
dispatch "$tmp/err.sh" "$tmp/elist"
results "$tmp/elist" "$tmp/eres" errors
fi

# a program nested deeper than the compiler's own recursion is E0100, with the code in the JSON of --json
# as well as in the text (the fuzzer reads the code from the JSON)
deep="$tmp/deep.stn"
{ printf 'fn main():\n    let x = '; head -c 200000 /dev/zero | tr '\0' '('; printf '1'; head -c 200000 /dev/zero | tr '\0' ')'; printf '\n'; } > "$deep"
got=$("$starnite" check --json "$deep" 2>&1 | head -1 | sed -n 's/.*"code":"\([^"]*\)".*/\1/p')
text=$("$starnite" check "$deep" 2>&1 | head -1)
if [ "$got" = E0100 ] && [ "$text" = 'error[E0100]: the program is nested too deeply to be compiled' ]; then pass=$((pass + 1))
else note "FAIL a program nested too deeply: json code '$got', text '$text'"; fail=$((fail + 1)); fi

# Output written before a file operation on a standard stream comes first (the C runtime writes out
# its buffer, as the interpreter does): stdout is a pipe here, which the corpus cannot give.
for mode in --interp "" --release; do
    got=$(cd "$root" && "$starnite" run $mode tests/stdio/stream_order.stn < /dev/null 2>&1 | cat)
    if [ "$got" = "first second third" ]; then pass=$((pass + 1))
    else note "FAIL stdio/stream_order ${mode:-debug}: got '$got'"; fail=$((fail + 1)); fi
done

# The checks of noalloc and inplace functions (section 9.6, compiler/verify.ml) take any name in
# generated C that they do not know to allocate. STN_VERIFY_NAMES lists such names: there must be
# none in the code of the corpus, or a function would be refused for an allocation it does not make.
# Each worker exits 0 whether or not it found a name, so a status from xargs is a worker lost.
if STN_VERIFY_NAMES=1 xargs -P "$jobs" -I{} sh -c '"$1" emit-c "$2" 2>&1 >/dev/null | grep "^unlisted: "; exit 0' _ "$starnite" {} < "$tmp/list" > "$tmp/unlisted"; then names_ok=1; else names_ok=0; fi
unlisted=$(sort -u "$tmp/unlisted")
if [ $names_ok = 0 ]; then note "FAIL the workers that look for unlisted names did not all finish"; fail=$((fail + 1))
elif [ -z "$unlisted" ]; then pass=$((pass + 1)); else note "FAIL names the checks of section 9.6 do not know:"; note "$unlisted"; fail=$((fail + 1)); fi

# test blocks, including rejection tests (section 20.2)
for f in "$here"/unit/*.stn; do
    if (cd "$root" && "$starnite" test "${f#"$root/"}") > "$tmp/unit" 2>&1; then pass=$((pass + 1))
    else note "FAIL unit/$(basename "$f")"; cat "$tmp/unit"; fail=$((fail + 1)); fi
done

# property and snapshot tests that fail (section 20.2): what the runner reports, with each input
# shrunk and its seed, against tests/testing/failing.out
(cd "$root" && "$starnite" test tests/testing/failing.stn) > "$tmp/failing" 2>&1; echo "exit $?" >> "$tmp/failing"
if cmp -s "$tmp/failing" "$here/testing/failing.out"; then pass=$((pass + 1))
else note "FAIL testing/failing"; diff "$here/testing/failing.out" "$tmp/failing" | head -10; fail=$((fail + 1)); fi

# Two tests whose snapshots would share a file: neither may write it, with --update-snapshots
# either. The stored copy is another value than both give, and must still be there afterwards.
cp -r "$here/testing" "$tmp/testing"
(cd "$tmp" && "$starnite" test --update-snapshots testing/failing.stn) > /dev/null 2>&1
if [ "$(cat "$tmp/testing/snapshots/failing/same.snap")" = 7 ]; then pass=$((pass + 1)); else note "FAIL a snapshot shared by two tests was overwritten"; fail=$((fail + 1)); fi

# a run of no cases would pass whatever a property says
if (cd "$root" && "$starnite" test --cases 0 tests/unit/testing_kinds.stn) > "$tmp/cases" 2>&1; then note "FAIL --cases 0 was accepted"; fail=$((fail + 1)); else pass=$((pass + 1)); fi

# bench blocks (section 20.3): the counters of each measure block and its budgets, one of them
# broken, against tests/testing/benches.out
(cd "$root" && "$starnite" test tests/testing/benches.stn) > "$tmp/benches" 2>&1; echo "exit $?" >> "$tmp/benches"
if cmp -s "$tmp/benches" "$here/testing/benches.out"; then pass=$((pass + 1))
else note "FAIL testing/benches"; diff "$here/testing/benches.out" "$tmp/benches" | head -10; fail=$((fail + 1)); fi

# the fuzzer's own checks (tests/fuzz/selftest.sh): negative fuzzing against this compiler, and the
# fuzzer against compilers with a fault put in, to see that it finds it and shrinks the program
# (CI runs them in the fuzz job, and SKIP_SELFTEST leaves them out here)
fuzz=${FUZZ:-"$root/_build/default/tests/fuzz/fuzz.exe"}
if [ "${SKIP_SELFTEST:-}" = 1 ]; then :
elif [ -x "$fuzz" ]; then
    if STARNITE="$starnite" FUZZ="$fuzz" "$here/fuzz/selftest.sh" > "$tmp/selftest" 2>&1; then ok=1; else ok=0; fi
    pass=$((pass + $(grep -c '^pass ' "$tmp/selftest")))
    if [ $ok = 0 ]; then
        cat "$tmp/selftest"
        n=$(grep -c '^FAIL ' "$tmp/selftest"); [ "$n" = 0 ] && n=1
        fail=$((fail + n))
    fi
else note "skipped: the fuzzer's own checks (no $fuzz; dune build makes it)"; fi

note "$pass passed, $fail failed"
[ $fail = 0 ]
