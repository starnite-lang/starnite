#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-3.0-or-later
# The region of a call (region.stn, section 10.3): for each starting number its Collatz path is kept
# as an array and a list, each step made after a label is joined as a string, then read and let go.
# Against the same program with nothing off the heap (heap, STN_NO_STACK=1), C with snprintf,
# realloc, malloc and free (region.c), Rust with format!, a Vec and a Box for each cell (region.rs),
# and, given a second checkout as BASE, the same program built by that checkout's compiler
# (previous): the best time of five runs in nanoseconds per number, the peak memory, and the size of
# the executable. Rust is left out when rustc is not there.
# usage: run.sh [COUNT] [BASE]
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
count=${1:-1000000}
base=${2:-}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
(cd "$repo" && "$repo/_build/default/compiler/main.exe" build --release "$here/region.stn" -o "$out/starnite")
(cd "$repo" && STN_NO_STACK=1 "$repo/_build/default/compiler/main.exe" build --release "$here/region.stn" -o "$out/heap")
builds="starnite heap"
if [ -n "$base" ]; then
    base=$(realpath "$base")
    (cd "$base" && "$base/_build/default/compiler/main.exe" build --release "$here/region.stn" -o "$out/previous")
    builds="$builds previous"
fi
${CC:-cc} -O2 -o "$out/c" "$here/region.c"
builds="$builds c"
if command -v rustc >/dev/null 2>&1 && rustc -C opt-level=3 -C overflow-checks=on -o "$out/rust" "$here/region.rs" 2>/dev/null; then builds="$builds rust"; fi
python3 - "$out" "$count" $builds <<'PY'
import os, subprocess, sys
out, count, builds = sys.argv[1], int(sys.argv[2]), sys.argv[3:]
totals = set()
print(f"{'build':9s} {'ns per number':>14s} {'peak MiB':>9s} {'size KiB':>9s}")
for exe in builds:
    best = None
    for _ in range(5):
        r, w = os.pipe(); os.write(w, f"{count}\n".encode()); os.close(w)
        p = subprocess.Popen([os.path.join(out, exe)], stdin=r, stdout=subprocess.PIPE); os.close(r)
        text = p.stdout.read().decode().split(); _, status, ru = os.wait4(p.pid, 0)
        if status != 0: sys.exit(f"{exe} failed")
        ns = int(text[0]); totals.add(text[1])
        if best is None or ns < best[0]: best = (ns, ru.ru_maxrss / 1024)
    size = os.path.getsize(os.path.join(out, exe)) / 1024
    print(f"{exe:9s} {best[0] / count:14.2f} {best[1]:9.1f} {size:9.1f}")
if len(totals) != 1: sys.exit(f"the builds disagree on the total: {totals}")
PY
