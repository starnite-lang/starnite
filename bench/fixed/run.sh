#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-3.0-or-later
# Fixed-size arrays (mat.stn): 4 by 4 matrices held by value in a struct and multiplied, against
# the same in C (mat.c): the best time of seven runs as each program measures its own products, in
# nanoseconds per product, the ratio to C and the peak memory of the process. Then the checks the
# compiler left in the program, from --explain-checks: none of an index.
# The number of products is the first argument (20 million by default).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
starnite=${STARNITE:-"$repo/_build/default/compiler/main.exe"}
rounds=${1:-20000000}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
(cd "$repo" && "$starnite" build --release "$here/mat.stn" -o "$out/starnite")
${CC:-cc} -O2 -falign-functions=64 -falign-loops=64 -o "$out/c" "$here/mat.c"
python3 - "$out" "$rounds" <<'PY'
import os, subprocess, sys
out, rounds = sys.argv[1], int(sys.argv[2])
best, sums = {}, set()
for _ in range(7):
    for exe in ("c", "starnite"):
        r, w = os.pipe(); os.write(w, f"{rounds}\n".encode()); os.close(w)
        p = subprocess.Popen([os.path.join(out, exe)], stdin=r, stdout=subprocess.PIPE); os.close(r)
        text = p.stdout.read().decode().split(); _, status, ru = os.wait4(p.pid, 0)
        if status != 0: sys.exit(f"{exe} failed")
        sums.add(f"{float(text[1]):.9g}")
        if exe not in best or int(text[0]) < best[exe][0]: best[exe] = (int(text[0]), ru.ru_maxrss / 1024)
if len(sums) != 1: sys.exit(f"the builds disagree on the sum of the cells: {sums}")
print(f"{'build':9s} {'ns per product':>15s} {'to C':>6s} {'peak MiB':>9s}")
for exe in ("c", "starnite"):
    print(f"{exe:9s} {best[exe][0] / rounds:15.2f} {best[exe][0] / best['c'][0]:5.2f}x {best[exe][1]:9.1f}")
PY
echo
echo "checks left in mat.stn:"
(cd "$repo" && "$starnite" check --explain-checks "bench/fixed/mat.stn" 2>&1)
