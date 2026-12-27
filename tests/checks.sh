#!/bin/sh
# SPDX-License-Identifier: GPL-3.0-or-later
# Check removal (sections 12.3 and 17.2). --explain-checks lists the checks the compiler could not
# remove: for tests/run/ranges.stn the list is compared with tests/checks/ranges.explain, so a check
# that stops being removed, or one that starts to be, shows as a difference. The programs that use
# removed checks give the same output with the analysis off (STN_NO_RANGES) and with every removed
# check kept as a test that stops the program (STN_CHECK_RANGES). The search of bench/pool_bfs,
# the gate of milestone 5 (section 21.5), tests one ref for each node it visits and none in the
# loop over the node's edges. A ref used with another pool stops a debug build (section 12.4).
here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
starnite=${STARNITE:-"$root/_build/default/compiler/main.exe"}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
fail=0; pass=0
check() { # name, expected file
    if cmp -s "$tmp/out" "$2"; then pass=$((pass + 1))
    else echo "FAIL checks/$1"; diff "$2" "$tmp/out" | head -10; fail=$((fail + 1)); fi
}
cd "$root" || exit 1
"$starnite" check --explain-checks tests/run/ranges.stn > "$tmp/out" 2>&1; echo "exit $?" >> "$tmp/out"
check "explain ranges" "$here/checks/ranges.explain"
# with the analysis off, every check is listed, and says why
STN_NO_RANGES=1 "$starnite" check --explain-checks tests/run/ranges.stn > "$tmp/out" 2>&1
if [ "$(grep -c 'kept: the range analysis is off' "$tmp/out")" -gt 40 ] && ! grep -v 'kept: the range analysis is off' "$tmp/out" | grep -q .; then pass=$((pass + 1))
else echo "FAIL checks/explain with the analysis off"; head -5 "$tmp/out"; fail=$((fail + 1)); fi
# a program with nothing left to check says so
printf 'fn main() ! io:\n    let xs = [1, 2, 3]\n    for i in 0..len(xs):\n        print(f"{xs[i]}")\n' > "$tmp/none.stn"
"$starnite" check --explain-checks "$tmp/none.stn" > "$tmp/out" 2>&1
if [ "$(cat "$tmp/out")" = "no checks to explain: none is left" ]; then pass=$((pass + 1))
else echo "FAIL checks/nothing to explain"; head -5 "$tmp/out"; fail=$((fail + 1)); fi
# the same answers whether the checks are removed, all kept, or kept as tests of the compiler
for name in ranges pools; do
    for how in STN_NO_RANGES STN_CHECK_RANGES; do
        env "$how=1" "$starnite" run --release "tests/run/$name.stn" < /dev/null > "$tmp/out" 2>&1; echo "exit $?" >> "$tmp/out"
        check "$name with $how" "$here/run/$name.out"
    done
done
# a removed check that would fail is a fault of the compiler, and a build that keeps them says so:
# here the generated C is given an index its `sure` form cannot hold
printf 'fn main() ! io:\n    let xs = [1, 2, 3]\n    var s = 0\n    for i in 0..len(xs):\n        s = s +%% xs[len(xs) - 1 - i]\n    print(f"{s}")\n' > "$tmp/fault.stn"
"$starnite" emit-c --release "$tmp/fault.stn" > "$tmp/fault.c" 2>&1
if grep -q 'stn_index_sure(' "$tmp/fault.c"; then
    sed 's/\[stn_index_sure(\([^,]*\),/[stn_index_sure(\1 + 7,/' "$tmp/fault.c" > "$tmp/fault2.c"
    if ${CC:-cc} -std=c11 -O1 -w -DSTN_CHECK_RANGES -fno-strict-aliasing -I"$root/runtime" -o "$tmp/fault" "$tmp/fault2.c" "$root/runtime/stn_runtime.c" -lm 2> "$tmp/cc.log"; then
        "$tmp/fault" > "$tmp/out" 2>&1; code=$?
        if [ $code = 2 ] && grep -q '^trap: compiler fault' "$tmp/out"; then pass=$((pass + 1))
        else echo "FAIL checks/compiler fault: exit $code"; head -5 "$tmp/out"; fail=$((fail + 1)); fi
    else echo "FAIL checks/compiler fault: the C did not build"; head -5 "$tmp/cc.log"; fail=$((fail + 1)); fi
else echo "FAIL checks/compiler fault: the check of the index was not removed"; fail=$((fail + 1)); fi
# a build that keeps the removed checks says so in the C it writes, so that whatever compiles the
# file, the C compiler or another backend, needs no flag of its own
STN_CHECK_RANGES=1 "$starnite" emit-c --release "$tmp/fault.stn" > "$tmp/kept.c" 2>&1
if grep -q '^#define STN_CHECK_RANGES 1' "$tmp/kept.c" && ! grep -q '^#define STN_CHECK_RANGES' "$tmp/fault.c"; then pass=$((pass + 1))
else echo "FAIL checks/the generated C does not say that removed checks are kept"; fail=$((fail + 1)); fi
# the gate: in the search of bench/pool_bfs one ref check is left, where a node leaves the queue,
# and none in the loop over its edges
"$starnite" check --explain-checks bench/pool_bfs/bfs.stn > "$tmp/out" 2>&1
first=$(grep -n '^fn bfs' bench/pool_bfs/bfs.stn | cut -d: -f1)
last=$(grep -n '^fn main' bench/pool_bfs/bfs.stn | cut -d: -f1)
edges=$(grep -n 'for v in g\[u\].edges' bench/pool_bfs/bfs.stn | cut -d: -f1)
in_bfs=$(awk -F: -v a="$first" -v b="$last" '$2 >= a && $2 < b' "$tmp/out" | grep -c 'ref check kept')
in_loop=$(awk -F: -v a="$edges" -v b="$last" '$2 > a && $2 < b' "$tmp/out" | grep -c 'ref check kept')
if [ "$in_bfs" = 1 ] && [ "$in_loop" = 0 ] && grep -q "bfs.stn:$edges:.*ref check kept" "$tmp/out"; then pass=$((pass + 1))
else echo "FAIL checks/pool_bfs: $in_bfs ref checks in bfs, $in_loop in the loop over the edges"; cat "$tmp/out"; fail=$((fail + 1)); fi
# fixed-size arrays (section 3.6): with the lengths in the types, the matrix products of
# bench/fixed test no index
"$starnite" check --explain-checks bench/fixed/mat.stn > "$tmp/out" 2>&1
if ! grep -q 'bounds check kept' "$tmp/out" && grep -q 'kept\|none is left' "$tmp/out"; then pass=$((pass + 1))
else echo "FAIL checks/fixed: a bounds check is left in bench/fixed/mat.stn"; cat "$tmp/out"; fail=$((fail + 1)); fi
# a ref of another pool: the interpreter and a debug build stop; a release build must not crash
for mode in --interp ""; do
    "$starnite" run $mode tests/checks/other_pool.stn < /dev/null > "$tmp/out" 2>&1; echo "exit $?" >> "$tmp/out"
    check "other pool ${mode:-debug}" "$here/checks/other_pool.out"
done
"$starnite" run --release tests/checks/other_pool.stn < /dev/null > "$tmp/out" 2>&1; code=$?
if [ $code = 0 ] || [ $code = 2 ]; then pass=$((pass + 1)); else echo "FAIL checks/other pool release: exit $code"; fail=$((fail + 1)); fi
echo "$pass passed, $fail failed"
[ "$fail" = 0 ]
