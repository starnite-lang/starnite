#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-3.0-or-later
# The library functions of the prelude, written in Starnite (stdlib.stn), against the same work with
# Rust's standard library, built with overflow checks on (stdlib.rs): the time of the work alone,
# its input made before the clock starts, as nanoseconds per unit (a byte of text, an element
# sorted, a lookup, a push and a pop, a number written and read back, a call), the best of five
# runs; the peak memory of the whole run; and a check that both print the same checksum. Rust is
# left out when rustc is not there.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
(cd "$repo" && "$repo/_build/default/compiler/main.exe" build --release "$here/stdlib.stn" -o "$out/starnite")
rust=0
if command -v rustc >/dev/null 2>&1; then rustc -C opt-level=3 -C overflow-checks=on -o "$out/rust" "$here/stdlib.rs" 2>/dev/null && rust=1; fi
python3 - "$out" "$rust" <<'PY'
import os, subprocess, sys, time
out, rust = sys.argv[1], sys.argv[2] == "1"
cases = ("upper", "replace", "count", "sort_by_key", "sort_by", "binary_search", "deque", "radix", "fixed")
def run(exe, case):
    best = None; check = None
    for _ in range(5):
        r, w = os.pipe(); os.write(w, case.encode()); os.close(w)
        p = subprocess.Popen([os.path.join(out, exe)], stdin=r, stdout=subprocess.PIPE); os.close(r)
        text = p.stdout.read().split(); _, status, ru = os.wait4(p.pid, 0)
        if status != 0 or len(text) != 3: sys.exit(f"{exe} {case} failed")
        check, ns, units = text[0], int(text[1]), int(text[2])
        per = ns / units
        if best is None or per < best[0]: best = (per, ru.ru_maxrss / 1024)
    return best, check
print(f"{'case':14s} {'unit':8s} {'starnite ns':>11s} {'MiB':>6s}" + (f" {'rust ns':>8s} {'MiB':>6s} {'ratio':>6s}" if rust else ""))
unit = {"upper": "byte", "replace": "byte", "count": "byte", "sort_by_key": "element", "sort_by": "element",
        "binary_search": "lookup", "deque": "push+pop", "radix": "number", "fixed": "call"}
for case in cases:
    (ts, ms), s = run("starnite", case)
    line = f"{case:14s} {unit[case]:8s} {ts:11.2f} {ms:6.1f}"
    if rust:
        (tr, mr), r = run("rust", case)
        if s != r: sys.exit(f"{case}: the checksums differ, {s.decode()} against {r.decode()}")
        line += f" {tr:8.2f} {mr:6.1f} {ts / tr:5.2f}x"
    print(line)
PY
