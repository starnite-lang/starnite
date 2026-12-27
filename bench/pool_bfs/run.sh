#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-3.0-or-later
# Breadth-first search over a graph in a Pool (bfs.stn), the gate of milestone 5 (section 21.5):
# against the same search in C with the nodes in an array and indexes for refs (bfs.c), and against
# itself with the range analysis off (kept, STN_NO_RANGES=1), which shows what removing checks is
# worth. For each graph size, the best time of seven runs as each program measures its own
# searches, in nanoseconds per edge followed, the ratio to C, and the peak memory of the process.
# Then the checks the compiler left in the search, from --explain-checks: the gate asks that the
# loop over a node's edges tests no ref.
# The sizes are the arguments (4096 and 262144 nodes by default: one graph that fits the cache and
# one that does not).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
starnite=${STARNITE:-"$repo/_build/default/compiler/main.exe"}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
(cd "$repo" && "$starnite" build --release "$here/bfs.stn" -o "$out/starnite")
(cd "$repo" && STN_NO_RANGES=1 "$starnite" build --release "$here/bfs.stn" -o "$out/kept")
${CC:-cc} -O2 -falign-functions=64 -falign-loops=64 -o "$out/c" "$here/bfs.c"
python3 - "$out" "${@:-4096 262144}" <<'PY'
import os, subprocess, sys
out, sizes = sys.argv[1], [int(x) for a in sys.argv[2:] for x in a.split()]
print(f"{'nodes':>8s} {'build':9s} {'ns per edge':>12s} {'to C':>6s} {'peak MiB':>9s}")
for n in sizes:
    edges = (5242880 // n) * n * 8
    best, sums = {}, set()
    for _ in range(7):
        for exe in ("c", "starnite", "kept"):
            r, w = os.pipe(); os.write(w, f"{n}\n".encode()); os.close(w)
            p = subprocess.Popen([os.path.join(out, exe)], stdin=r, stdout=subprocess.PIPE); os.close(r)
            text = p.stdout.read().decode().split(); _, status, ru = os.wait4(p.pid, 0)
            if status != 0: sys.exit(f"{exe} failed")
            sums.add(text[1])
            if exe not in best or int(text[0]) < best[exe][0]: best[exe] = (int(text[0]), ru.ru_maxrss / 1024)
    if len(sums) != 1: sys.exit(f"the builds disagree on the sum of the distances: {sums}")
    for exe in ("c", "starnite", "kept"):
        print(f"{n:8d} {exe:9s} {best[exe][0] / edges:12.2f} {best[exe][0] / best['c'][0]:5.2f}x {best[exe][1]:9.1f}")
PY
echo
echo "checks left in bfs (lines 25 to 46 of bfs.stn):"
(cd "$repo" && "$starnite" check --explain-checks "bench/pool_bfs/bfs.stn" 2>&1) | awk -F: '$2 >= 25 && $2 <= 46'
