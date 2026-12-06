#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-3.0-or-later
# Binary trees (trees.stn): trees built by a function and walked, then let go, which allocator
# passing makes in a region of the value stack (section 10.4). Against the same program with every
# tree on the heap (heap, STN_NO_STACK=1), C with malloc and free (trees.c) and Rust with a Box for
# each node (trees.rs): the best time of five runs, in nanoseconds per node, and the peak memory.
# Rust is left out when rustc is not there. The depth is the first argument (16 by default).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
depth=${1:-16}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
(cd "$repo" && "$repo/_build/default/compiler/main.exe" build --release "$here/trees.stn" -o "$out/starnite")
(cd "$repo" && STN_NO_STACK=1 "$repo/_build/default/compiler/main.exe" build --release "$here/trees.stn" -o "$out/heap")
${CC:-cc} -O2 -o "$out/c" "$here/trees.c"
builds="starnite heap c"
if command -v rustc >/dev/null 2>&1 && rustc -C opt-level=3 -C overflow-checks=on -o "$out/rust" "$here/trees.rs" 2>/dev/null; then builds="$builds rust"; fi
python3 - "$out" "$depth" $builds <<'PY'
import os, subprocess, sys
out, depth, builds = sys.argv[1], int(sys.argv[2]), sys.argv[3:]
# the nodes made: for each depth d from 4 by 2, 2^(depth - d + 4) trees of 2^d - 1 nodes
nodes = sum((1 << (depth - d + 4)) * ((1 << d) - 1) for d in range(4, depth + 1, 2))
totals = set()
print(f"{'build':9s} {'ns per node':>12s} {'peak MiB':>9s}")
for exe in builds:
    best = None
    for _ in range(5):
        r, w = os.pipe(); os.write(w, f"{depth}\n".encode()); os.close(w)
        p = subprocess.Popen([os.path.join(out, exe)], stdin=r, stdout=subprocess.PIPE); os.close(r)
        text = p.stdout.read().decode().split(); _, status, ru = os.wait4(p.pid, 0)
        if status != 0: sys.exit(f"{exe} failed")
        ns = int(text[0]); totals.add(text[1])
        if best is None or ns < best[0]: best = (ns, ru.ru_maxrss / 1024)
    print(f"{exe:9s} {best[0] / nodes:12.2f} {best[1]:9.1f}")
if len(totals) != 1: sys.exit(f"the builds disagree on the total: {totals}")
PY
