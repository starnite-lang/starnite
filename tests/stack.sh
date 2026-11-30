#!/bin/sh
# SPDX-License-Identifier: GPL-3.0-or-later
# Closures, cells and the boxes of trait values in the stack frame (sections 10.1 and 10.2), checked beyond the corpus. The
# corpus runs every program with the closures that stay built in the frame, which is what the
# compiler does. Here each program of tests/run that has a closure, a local function or a trait value is built
# again with STN_NO_STACK, which puts every closure, cell and box on the heap, in debug and
# release: the output must be the one in its .out file each time, so where a closure is kept
# changes nothing a program can see.
here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
starnite=${STARNITE:-"$root/_build/default/compiler/main.exe"}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
fail=0; pass=0
for f in "$here"/run/*.stn; do
    name=$(basename "$f" .stn)
    grep -q 'fn(\|^  *fn \|any ' "$f" || continue
    [ -f "$here/run/$name.stdin-dir" ] && continue
    rel=${f#"$root/"}
    for mode in "" --release; do
        (cd "$root" && STN_NO_STACK=1 "$starnite" run $mode "$rel" < /dev/null > "$tmp/out" 2>&1; echo "exit $?" >> "$tmp/out")
        if cmp -s "$tmp/out" "$here/run/$name.out"; then pass=$((pass + 1))
        else echo "FAIL stack/$name every closure on the heap ${mode:-debug}"; diff "$here/run/$name.out" "$tmp/out" | head -10; fail=$((fail + 1)); fi
    done
done
echo "$pass passed, $fail failed"
[ "$fail" = 0 ]
