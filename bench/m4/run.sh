#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-3.0-or-later
# What milestone 4 costs (sections 6.3 to 6.5, 7.3, 18): each case of handlers.stn against its
# counterpart in handlers.c, as nanoseconds per turn of its loop, and the gate of the milestone,
# a file copied a line at a time under `with` (copy.stn), against copy.c on the same file: the
# best wall time of five runs, the peak memory, and the size of each program on disk.
# LINES sets the number of lines of the file that is copied (default two million, about 100 MB).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
starnite=${STARNITE:-"$repo/_build/default/compiler/main.exe"}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
(cd "$repo" && "$starnite" build --release "$here/handlers.stn" -o "$out/handlers-stn")
(cd "$repo" && "$starnite" build --release "$here/copy.stn" -o "$out/copy-stn")
${CC:-cc} -O2 -falign-functions=64 -falign-loops=64 -o "$out/handlers-c" "$here/handlers.c"
${CC:-cc} -O2 -falign-functions=64 -falign-loops=64 -o "$out/copy-c" "$here/copy.c"
${CC:-cc} -O2 -static -o "$out/measure" "$here/measure.c" 2>/dev/null || ${CC:-cc} -O2 -o "$out/measure" "$here/measure.c"
python3 - "$out" "${LINES:-2000000}" <<'PY'
import os, subprocess, sys
out, lines = sys.argv[1], int(sys.argv[2])
def run(argv):
    best, peak, text = None, 0, b""
    for _ in range(5):
        p = subprocess.run([f"{out}/measure"] + argv, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if p.returncode != 0: sys.exit(f"{argv}: status {p.returncode}")
        dt, kb = p.stderr.split()[-2:]
        text = p.stdout.strip()
        best = float(dt) if best is None else min(best, float(dt)); peak = max(peak, int(kb))
    return best, peak, text
# the turns of each case: fewer where a turn unwinds
cases = [("op", 200_000_000), ("state", 200_000_000), ("closure", 200_000_000), ("resume", 100_000_000),
         ("abort", 10_000_000), ("fail", 10_000_000), ("with", 200_000_000), ("manual", 200_000_000), ("ffi", 50_000_000)]
print(f"{'case':9s} {'starnite ns':>12s} {'c ns':>8s} {'ratio':>7s} {'peak MiB':>9s} {'c MiB':>7s}")
for case, n in cases:
    ts, ps, a = run([f"{out}/handlers-stn", case, str(n)])
    tc, pc, b = run([f"{out}/handlers-c", case, str(n)])
    if a != b: sys.exit(f"{case}: outputs differ: {a} and {b}")
    # the time of a run of no turns is the start of the program, not the case
    zs, _, _ = run([f"{out}/handlers-stn", case, "0"]); zc, _, _ = run([f"{out}/handlers-c", case, "0"])
    ns, nc = (ts - zs) / n * 1e9, (tc - zc) / n * 1e9
    print(f"{case:9s} {ns:12.2f} {nc:8.2f} {ns / nc if nc > 0.005 else float('nan'):6.2f}x {ps / 1024:9.1f} {pc / 1024:7.1f}")
src = f"{out}/from.txt"
with open(src, "w") as f:
    for i in range(lines):
        f.write(f"line {i}: " + "the quick brown fox jumps over the lazy dog "[: 10 + (i * 7919) % 70] + "\n")
ts, ps, a = run([f"{out}/copy-stn", src, f"{out}/to-stn.txt"])
tc, pc, b = run([f"{out}/copy-c", src, f"{out}/to-c.txt"])
same = open(src, "rb").read() == open(f"{out}/to-stn.txt", "rb").read() == open(f"{out}/to-c.txt", "rb").read()
if a != b or not same: sys.exit(f"copy: the copies differ ({a}, {b})")
mb = os.path.getsize(src) / 1e6
print(f"\nfile copy, {lines} lines, {mb:.0f} MB")
print(f"{'':9s} {'seconds':>9s} {'MB/s':>8s} {'ns/line':>8s} {'peak MiB':>9s} {'on disk KB':>11s}")
for name, t, p in (("starnite", ts, ps), ("c", tc, pc)):
    exe = f"{out}/copy-{'stn' if name == 'starnite' else 'c'}"
    print(f"{name:9s} {t:9.3f} {mb / t:8.0f} {t / lines * 1e9:8.1f} {p / 1024:9.1f} {os.path.getsize(exe) / 1024:11.1f}")
print(f"ratio     {ts / tc:8.2f}x")
print(f"\nhandlers: {os.path.getsize(out + '/handlers-stn') / 1024:.1f} KB on disk, and {os.path.getsize(out + '/handlers-c') / 1024:.1f} KB in C")
PY
