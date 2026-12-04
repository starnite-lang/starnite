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
# each program is checked by a process of its own, one for each processor (JOBS), with the runtime
# compiled once for each set of flags (STN_RUNTIME_CACHE); the results are read back in order
jobs=${JOBS:-$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 2)}
export STN_RUNTIME_CACHE=${STN_RUNTIME_CACHE:-"$tmp/runtime"}
export here root starnite tmp
mkdir -p "$tmp/res"
cat > "$tmp/one.sh" <<'ONE'
f=$1
name=$(basename "$f" .stn)
grep -q 'fn(\|^  *fn \|any ' "$f" || exit 0
[ -f "$here/run/$name.stdin-dir" ] && exit 0
rel=${f#"$root/"}
out="$tmp/out.$name"
for mode in "" --release; do
    (cd "$root" && STN_NO_STACK=1 "$starnite" run $mode "$rel" < /dev/null > "$out" 2>&1; echo "exit $?" >> "$out")
    if cmp -s "$out" "$here/run/$name.out"; then echo pass
    else echo "FAIL stack/$name every closure on the heap ${mode:-debug}"; diff "$here/run/$name.out" "$out" | head -10; echo FAILED; fi
done > "$tmp/res/$name" 2>&1
rm -f "$out"
ONE
ls "$here"/run/*.stn | xargs -P "$jobs" -n 1 sh "$tmp/one.sh"
for r in "$tmp"/res/*; do
    [ -f "$r" ] || continue
    grep -v '^pass$\|^FAILED$' "$r"
    pass=$((pass + $(grep -c '^pass$' "$r")))
    fail=$((fail + $(grep -c '^FAILED$' "$r")))
done
echo "$pass passed, $fail failed"
[ "$fail" = 0 ]
