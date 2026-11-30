#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-3.0-or-later
# Closures and trait values that stay in the stack frame (closures.stn), against the same program with every
# closure and cell on the heap (heap), and against Rust's closures, static, behind &dyn Fn and
# boxed at each call (closures.rs): the best wall time of five runs as nanoseconds per call, and
# the peak memory. Rust is left out when rustc is not there.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
(cd "$repo" && "$repo/_build/default/compiler/main.exe" build --release "$here/closures.stn" -o "$out/starnite")
(cd "$repo" && STN_NO_STACK=1 "$repo/_build/default/compiler/main.exe" build --release "$here/closures.stn" -o "$out/heap")
rust=0
if command -v rustc >/dev/null 2>&1; then rustc -C opt-level=3 -C overflow-checks=on -o "$out/rust" "$here/closures.rs" 2>/dev/null && rust=1; fi
python3 - "$out" "$rust" <<'PY'
import os, subprocess, sys, time
out, rust = sys.argv[1], sys.argv[2] == "1"
names = ("direct", "arg", "named", "cell", "each", "kept", "boxed")
cases = [("starnite", c) for c in names] + [("heap", c) for c in names if c != "direct"]
if rust: cases += [("rust", c) for c in ("arg-static", "arg-dyn", "arg-box", "each-static", "each-dyn", "boxed-dyn", "boxed-box")]
sums = {}
print(f"{'build':9s} {'case':12s} {'ns per call':>12s} {'peak MiB':>9s}")
for exe, case in cases:
    best = None
    for _ in range(5):
        r, w = os.pipe(); os.write(w, case.encode()); os.close(w)
        t0 = time.perf_counter()
        p = subprocess.Popen([os.path.join(out, exe)], stdin=r, stdout=subprocess.PIPE); os.close(r)
        text = p.stdout.read().strip(); _, status, ru = os.wait4(p.pid, 0)
        wall = time.perf_counter() - t0
        if status != 0: sys.exit(f"{exe} {case} failed")
        if best is None or wall < best[0]: best = (wall, ru.ru_maxrss / 1024)
    sums.setdefault(case.split("-")[0], set()).add(text)
    print(f"{exe:9s} {case:12s} {best[0] / 100e6 * 1e9:12.2f} {best[1]:9.1f}")
if any(len(v) != 1 for k, v in sums.items() if k not in ("direct",)): sys.exit(f"the cases disagree on a sum: {sums}")
PY
