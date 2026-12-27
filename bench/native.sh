#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-3.0-or-later
# The native backend against the C backend (section 11.7), over every benchmark program here:
# each is built --release both ways and run on the same inputs. For each case, the best wall
# time of REPS runs (default 5) either way and their ratio, and the peak memory; for each
# program, how long the build took and how large the executable is. The two must print the same
# thing, but for the times a program prints of itself: what changes from run to run of one
# executable is not compared. Ends with the geometric mean of the ratios and the worst.
#   bench/native.sh [program...]     the programs by name: centroid, maps, priority, ...
# The runtime is compiled once into a cache before anything is timed, so a build time here is
# the compiler, the code generation and the link, not the runtime.
set -euo pipefail
# the two builds are told apart by --native alone: a backend chosen in the caller's environment
# would make them the same build
unset STN_BACKEND
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/.." && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export STN_RUNTIME_CACHE="$out/runtime"
python3 - "$repo" "$out" "${REPS:-5}" "$@" <<'PY'
import math, os, subprocess, sys, time
repo, out, reps, want = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4:]
star = f"{repo}/_build/default/compiler/main.exe"
def cases(path): return open(f"{repo}/{path}").read().split()
progs = {
    "centroid": ("bench/centroid.stn", [""]), "nbody": ("bench/nbody.stn", [""]),
    "spectral": ("bench/spectral.stn", [""]), "mandelbrot": ("bench/mandelbrot.stn", [""]),
    "trees": ("bench/trees/trees.stn", ["16\n"]), "build": ("bench/build/build.stn", ["1000000\n"]),
    "grow": ("bench/grow/grow.stn", ["1000000\n"]),
    "closures": ("bench/closures/closures.stn", ["direct", "arg", "named", "cell", "each", "kept", "boxed"]),
    "iter": ("bench/iter/iter.stn", ["loop", "iter", "loop3", "iter3", "array"]),
    "stdlib": ("bench/stdlib/stdlib.stn", ["upper", "replace", "count", "sort_by_key", "sort_by", "binary_search", "deque", "radix", "fixed"]),
    "counting": ("bench/counting/counting.stn", ["accumulate", "alias", "push_last", "grow", "list_map", "list_sum"]),
    "small_maps": ("bench/small_maps/small_maps.stn", ["2\n", "8\n", "16\n"]),
    "maps": ("bench/maps/maps.stn", [c + "\n1\n" for c in cases("bench/maps/cases.txt")]),
    "priority": ("bench/priority/bench.stn", [c + "\n1\n" for c in cases("bench/priority/cases.txt")]),
    "write": ("bench/write/write.stn", ["whole", "pieces"]),
}
def run(exe, inp):
    best, texts = None, []
    for _ in range(max(reps, 2)):
        r, w = os.pipe(); os.write(w, inp.encode()); os.close(w)
        t0 = time.perf_counter()
        p = subprocess.Popen([exe], stdin=r, stdout=subprocess.PIPE); os.close(r)
        text = p.stdout.read(); _, status, ru = os.wait4(p.pid, 0)
        wall = time.perf_counter() - t0
        if status != 0: return None, None, None
        texts.append(text.split())
        if best is None or wall < best[0]: best = (wall, ru.ru_maxrss / 1024)
    # the words that every run printed alike
    steady = [all(len(t) == len(texts[0]) and t[i] == texts[0][i] for t in texts) for i in range(len(texts[0]))]
    return best[0], best[1], (texts[0], steady)
def same(a, b):
    (ta, sa), (tb, sb) = a, b
    return len(ta) == len(tb) and all(x == y for x, y, s, t in zip(ta, tb, sa, sb) if s and t)
ratios, bad = [], 0
print(f"{'program':10s} {'case':26s} {'native s':>9s} {'C s':>9s} {'ratio':>6s} {'nat MiB':>8s} {'C MiB':>8s}")
for name in want or list(progs):
    src, inputs = progs[name]
    built = {}
    for kind, flag in (("native", ["--native"]), ("c", [])):
        t0 = time.perf_counter()
        r = subprocess.run([star, "build", "--release", *flag, src, "-o", f"{out}/{name}-{kind}"], cwd=repo, capture_output=True, text=True)
        if r.returncode != 0: sys.exit(f"{name}: the {kind} build failed: {r.stderr.strip()[:300]}")
        built[kind] = time.perf_counter() - t0
    if name == (want or list(progs))[0]:
        # the first builds also compiled the runtime: once more for the time
        for kind, flag in (("native", ["--native"]), ("c", [])):
            t0 = time.perf_counter()
            subprocess.run([star, "build", "--release", *flag, src, "-o", f"{out}/{name}-{kind}"], cwd=repo, capture_output=True, check=True)
            built[kind] = time.perf_counter() - t0
    size = {k: os.path.getsize(f"{out}/{name}-{k}") / 1024 for k in built}
    print(f"{name:10s} {'(build s, then KiB)':26s} {built['native']:9.2f} {built['c']:9.2f} {'':6s} {size['native']:8.0f} {size['c']:8.0f}")
    for inp in inputs:
        tn, mn, xn = run(f"{out}/{name}-native", inp); tc, mc, xc = run(f"{out}/{name}-c", inp)
        label = inp.split("\n")[0][:26]
        if tn is None or tc is None: print(f"{name:10s} {label:26s} FAILED to run"); bad += 1; continue
        note = "" if same(xn, xc) else "  THE OUTPUTS DIFFER"
        bad += note != ""
        print(f"{name:10s} {label:26s} {tn:9.3f} {tc:9.3f} {tn / tc:6.2f} {mn:8.1f} {mc:8.1f}{note}")
        ratios.append(tn / tc)
if ratios:
    print(f"geometric mean of the ratios: {math.exp(sum(map(math.log, ratios)) / len(ratios)):.2f} over {len(ratios)} cases; worst {max(ratios):.2f}")
sys.exit(1 if bad else 0)
PY
