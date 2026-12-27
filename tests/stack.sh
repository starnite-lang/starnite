#!/bin/sh
# SPDX-License-Identifier: GPL-3.0-or-later
# Closures, cells, the boxes of trait values, arrays, strings and the results of builders off the heap (sections 10.1 to 10.4), checked beyond the corpus. The
# corpus runs every program with the closures that stay built in the frame, which is what the
# compiler does. Here each program of tests/run that has a closure, a local function, a trait value, a match,
# a joined string, a comprehension or an array that starts empty is built again with STN_NO_STACK, which puts all of them on the heap, in debug and
# release: the output must be the one in its .out file each time, so where a closure is kept
# changes nothing a program can see.
here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
starnite=${STARNITE:-"$root/_build/default/compiler/main.exe"}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
fail=0; pass=0
# each program is checked by a process of its own, one for each processor (JOBS), with the runtime
# compiled once for each set of flags (STN_RUNTIME_CACHE); the results are read back in order
jobs=${JOBS:-$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 2)}
export STN_RUNTIME_CACHE=${STN_RUNTIME_CACHE:-"$tmp/runtime"}
export here root starnite tmp
mkdir -p "$tmp/res"
cat > "$tmp/one.sh" <<'ONE'
f=$1
name=$(basename "$f" .stn)
res="$tmp/res/$name"
# a program with nothing to check here still reports, so that a report missing is a worker lost
if ! grep -q 'fn(\|^  *fn \|any \|local \|match \|= f"\|= \[.* for \|= \[\]$' "$f" || [ -f "$here/run/$name.stdin-dir" ]; then : > "$res"; exit 0; fi
rel=${f#"$root/"}
out="$tmp/out.$name"
for mode in "" --release; do
    (cd "$root" && STN_NO_STACK=1 "$starnite" run $mode "$rel" < /dev/null > "$out" 2>&1; echo "exit $?" >> "$out")
    if cmp -s "$out" "$here/run/$name.out"; then echo pass
    else echo "FAIL stack/$name every closure on the heap ${mode:-debug}"; diff "$here/run/$name.out" "$out" | head -10; echo FAILED; fi
done > "$res.part" 2>&1
mv "$res.part" "$res"
rm -f "$out"
ONE
# A report is moved into place only when its worker has finished: a worker that failed to start,
# or was killed part way, leaves none, and that is a failure, as is xargs failing.
ls "$here"/run/*.stn > "$tmp/list"
xargs -P "$jobs" -n 1 sh "$tmp/one.sh" < "$tmp/list" || { echo "FAIL the workers: xargs exited with status $?"; fail=$((fail + 1)); }
while read -r f; do
    name=$(basename "$f" .stn); r="$tmp/res/$name"
    if [ ! -f "$r" ]; then echo "FAIL stack/$name: no complete report (its worker did not finish)"; fail=$((fail + 1)); continue; fi
    grep -v '^pass$\|^FAILED$' "$r"
    pass=$((pass + $(grep -c '^pass$' "$r")))
    fail=$((fail + $(grep -c '^FAILED$' "$r")))
done < "$tmp/list"
# Where data built here is placed (sections 10.3 and 10.4): the corpus shows only that a program
# does the same either way, so a change that stopped placing anything would pass it. For a program
# of tests/run, the functions that should build cells on the value stack, or have a region of the
# call, and the ones that should do neither.
placed_in() {   # file, the C pattern that marks a placement: the functions of the file it is in
    name=$(basename "$1" .stn)
    (cd "$root" && "$starnite" emit-c --release "$1") 2>/dev/null \
        | awk -v pat="$2" '/^(STN_HOT )?static [^;]*\) \{$/ { fn = $0 } index($0, pat) { print fn }' \
        | sed -n "s/.*fn_${name}__\([a-z_]*[a-z]\).*/\1/p" | sed 's/__n[0-9_]*$//' | sort -u | tr '\n' ' '
}
expect() {   # what, the placed functions, should, should not
    for f in $3; do
        case " $2 " in *" $f "*) pass=$((pass + 1));; *) echo "FAIL stack/$1: $f is not placed"; fail=$((fail + 1));; esac
    done
    for f in $4; do
        case " $2 " in *" $f "*) echo "FAIL stack/$1: $f is placed"; fail=$((fail + 1));; *) pass=$((pass + 1));; esac
    done
}
vs_cell='stn_vs_alloc(STN_VS_ROUND(sizeof(struct box_'
region='stn_region _rg'
expect "built_here on the value stack" "$(placed_in tests/run/built_here.stn "$vs_cell")" \
    "count_down zigzag with_builder one_let first_over in_branches" "last_only after_string kept"
expect "built_here in the region" "$(placed_in tests/run/built_here.stn "$region")" \
    "after_string" "last_only kept count_down"
expect "call_region in the region" "$(placed_in tests/run/call_region.stn "$region")" \
    "list_after_string list_after_builder array_after_string big_array early failing breaking nested grow_while_looping" \
    "inside deep from_closure over_iter by_value by_trait"
echo "$pass passed, $fail failed"
[ "$fail" = 0 ]
