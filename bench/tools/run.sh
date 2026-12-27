#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-3.0-or-later
# Measures the tools of section 19.5 (starnite fmt, doc and lsp): time, peak memory and what they
# write, on programs of three sizes that this script makes, and on the programs of the repository.
#
#   bench/tools/run.sh [--rounds N] [--base CHECKOUT] [--output FILE]
#
# A program of size n is n groups of five items (a documented function with an example, a type,
# and three functions that use them), 29 lines a group. Each command is run N times (default 5)
# under bench/maps/rusage.c, which gives the CPU time of the process, user and system together,
# and its peak resident memory; the median of the runs is reported. `starnite check` is there
# for scale: the tools read a program with the same passes. The language server is driven by
# tests/lsp/client.ml: an edit that puts an error in the file and one that takes it out, 30 times,
# timed from the edit to the diagnostics that answer it, with the server's memory read from /proc
# at the end. --base names a checkout of an earlier starnite, built, whose size and check times
# are reported beside these.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
rounds=5 base= output=
while [ $# -gt 0 ]; do
    case $1 in
        --rounds) rounds=$2; shift 2 ;;
        --base) base=$(realpath "$2"); shift 2 ;;
        --output) output=$2; shift 2 ;;
        *) echo "run.sh: unknown argument $1" >&2; exit 2 ;;
    esac
done
starnite=${STARNITE:-"$repo/_build/default/compiler/main.exe"}
client="$repo/_build/default/tests/lsp/client.exe"
[ -x "$starnite" ] && [ -x "$client" ] || { echo "run.sh: build first (dune build)" >&2; exit 2; }
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
${CC:-cc} -O2 -o "$tmp/rusage" "$repo/bench/maps/rusage.c"
cd "$tmp"

generate() { # groups
    awk -v n="$1" 'BEGIN {
        print "# A program made for measuring the tools: " n " groups of functions."
        for (i = 1; i <= n; i++) {
            print ""
            print "## Sums the numbers up to `n`, in group " i "."
            print "##"
            print "##     >>> sum_to_" i "(4)"
            print "##     10"
            print "fn sum_to_" i "(n: Int) -> Int:"
            print "    var total = 0"
            print "    for k in 0..n + 1:"
            print "        total += k"
            print "    total"
            print ""
            print "## A point of group " i "."
            print "type Point_" i " = struct(x: Int, y: Int)"
            print ""
            print "fn shift_" i "(p: Point_" i ", by: Int) -> Point_" i ":"
            print "    Point_" i "(p.x + by, p.y + by)"
            print ""
            print "fn label_" i "(p: Point_" i ") -> Str:"
            print "    if p.x > p.y:"
            print "        f\"right {p.x}\""
            print "    else:"
            print "        f\"up {p.y}\""
            print ""
            print "fn parse_" i "(text: Str) -> Int:"
            print "    let n = parse_int(text)"
            print "    match n % 3:"
            print "        0 -> sum_to_" i "(n)"
            print "        1 -> n * 2"
            print "        _ -> shift_" i "(Point_" i "(n, n), 1).x"
        }
        print ""
        print "fn main():"
        print "    print(label_1(shift_1(Point_1(1, 2), 3)))"
        print "    match try parse_" n "(\"12\"):"
        print "        Ok(v) -> print(f\"{v}\")"
        print "        Err(e) -> print(\"bad\")"
    }' > "p$1.stn"
}

# the median CPU time (ms) and peak memory (KiB) of a command over the rounds
measure() {
    local i cpu=() mem=() line
    for i in $(seq "$rounds"); do
        line=$("$tmp/rusage" "$@" 2>/dev/null | tail -1) || true
        cpu+=("$(echo "$line" | awk '{printf "%.1f", $(NF-1) / 1e6}')")
        mem+=("$(echo "$line" | awk '{print $NF}')")
    done
    printf '%s ms, %s KiB' "$(printf '%s\n' "${cpu[@]}" | sort -n | sed -n "$(((rounds + 1) / 2))p")" \
        "$(printf '%s\n' "${mem[@]}" | sort -n | sed -n "$(((rounds + 1) / 2))p")"
}
row() { printf '| %s | %s |\n' "$1" "$2"; }

report() {
    echo "## The tools of section 19.5: time, memory and size"
    echo
    echo "$(uname -sm), $(getconf _NPROCESSORS_ONLN) processors; median of $rounds runs; CPU time of the whole process and its peak resident memory."
    echo
    echo "| The compiler | |"
    echo "| --- | --- |"
    row "\`starnite\`, the one executable with every tool" "$(stat -c %s "$starnite") bytes"
    if [ -n "$base" ]; then row "the same at the base" "$(stat -c %s "$base/_build/default/compiler/main.exe") bytes"; fi
    for n in 40 400 2000; do
        generate "$n"
        f="p$n.stn"
        lines=$(wc -l < "$f"); bytes=$(stat -c %s "$f")
        echo
        echo "| A program of $lines lines ($bytes bytes) | CPU time, peak memory |"
        echo "| --- | --- |"
        row "\`starnite check\`, for scale" "$(measure "$starnite" check "$f")"
        if [ -n "$base" ]; then row "\`starnite check\` at the base" "$(measure "$base/_build/default/compiler/main.exe" check "$f")"; fi
        row "\`starnite fmt --check\`, the file in the style already" "$(measure "$starnite" fmt --check "$f")"
        sed -E -e 's/^( +)/\1\1/' -e 's/$/  /' "$f" > spoilt.stn
        row "\`starnite fmt --check\`, every line of it to change" "$(measure "$starnite" fmt --check spoilt.stn)"
        if [ "$n" != 2000 ]; then
            row "\`starnite doc --no-test\`" "$(measure "$starnite" doc "$f" -o "doc$n" --no-test)"
            row "\`starnite doc\`, with its $n examples run" "$(measure "$starnite" doc "$f" -o "doc$n")"
            row "the pages it writes" "$(find "doc$n" -type f | wc -l) files, $(cat "doc$n"/* | wc -c) bytes"
            printf 'open %s\ndiagnostics %s\ntime %s 30\n' "$f" "$f" "$f" > lsp.script
            row "\`starnite lsp\`" "$("$client" "$starnite" lsp.script | sed -n 's/^time [^:]*: //p')"
        fi
    done
    echo
    echo "| The programs of the repository | CPU time, peak memory |"
    echo "| --- | --- |"
    mkdir -p tree
    (cd "$repo" && cp -r tests/run tests/unit bench examples "$tmp/tree/" 2>/dev/null)
    rm -rf tree/bench/tools
    count=$(find tree -name '*.stn' | wc -l); lines=$(find tree -name '*.stn' -exec cat {} + | wc -l)
    row "\`starnite fmt --check\` on $count files, $lines lines" "$(measure "$starnite" fmt --check tree)"
    cp "$repo/tests/lsp/project/app.stn" . && mkdir -p geometry && cp "$repo"/tests/lsp/project/geometry/*.stn geometry/
    printf 'open app.stn\ndiagnostics app.stn\ntime app.stn 30\n' > lsp.script
    row "\`starnite lsp\` on tests/lsp/project/app.stn and its two modules" "$("$client" "$starnite" lsp.script | sed -n 's/^time [^:]*: //p')"
}
if [ -n "$output" ]; then report | tee "$output"; else report; fi
