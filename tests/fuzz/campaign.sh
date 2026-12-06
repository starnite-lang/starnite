#!/bin/sh
# SPDX-License-Identifier: GPL-3.0-or-later
# A fuzzing campaign (section 21.2) split across the processors: `campaign.sh --count N [options]`
# runs one fuzzer for each processor (JOBS), each on its own range of consecutive seeds, N in all,
# with the other options as given (--shrink, --crash, --keep DIR, ...). A case is still a seed, and
# is replayed as before with `fuzz.exe --seed <case> --count 1`. With --keep DIR each fuzzer keeps
# its failing programs in DIR/<worker>. The reports are printed in order; the campaign fails when
# any part of it does. The first seed is random unless --seed says it.
here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$(dirname "$here")")
fuzz=${FUZZ:-"$root/_build/default/tests/fuzz/fuzz.exe"}
jobs=${JOBS:-$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 2)}
# the runtime is compiled once for each set of flags, for every program the fuzzer builds
export STN_RUNTIME_CACHE=${STN_RUNTIME_CACHE:-"$(mktemp -d)"}
count=50; seed=""; keep=""; rest=""
while [ $# -gt 0 ]; do
    case $1 in
        --count) count=$2; shift 2 ;;
        --seed) seed=$2; shift 2 ;;
        --keep) keep=$2; shift 2 ;;
        *) rest="$rest $1"; shift ;;
    esac
done
# each fuzzer makes only its own DIR/<worker>, so DIR itself must be there
[ -z "$keep" ] || mkdir -p "$keep"
[ -n "$seed" ] || seed=$(od -An -N3 -tu4 /dev/urandom | tr -d ' ')
per=$(( (count + jobs - 1) / jobs ))
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
echo "campaign: $count programs from seed $seed, $jobs at once"
i=0; left=$count; pids=""
while [ $left -gt 0 ]; do
    n=$per; [ $n -gt $left ] && n=$left
    s=$((seed + i * per))
    k=""; [ -n "$keep" ] && k="--keep $keep/$i"
    # shellcheck disable=SC2086
    "$fuzz" --count "$n" --seed "$s" $k $rest > "$tmp/out.$i" 2>&1 &
    pids="$pids $!"
    i=$((i + 1)); left=$((left - n))
done
status=0; j=0
for pid in $pids; do
    wait "$pid" || status=1
    echo "--- seeds $((seed + j * per)) on"
    cat "$tmp/out.$j"
    j=$((j + 1))
done
exit $status
