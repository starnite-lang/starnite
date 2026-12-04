#!/bin/sh
# SPDX-License-Identifier: GPL-3.0-or-later
# Functions that yield (section 10.6), checked two ways beyond the corpus. A local of such a
# function stays a C local only when the compiler has shown that no value of it is needed after
# a stop; everything else is kept in the frame. And a for loop over a call of a yielding function
# in sight is written with the function in place of the loop, with no iterator at all, which is
# how the corpus runs these tests. So each tests/run/yield_*.stn is
#   1. built again with STN_NO_FUSE, which makes an iterator for every loop that is not over a
#      function that yields from itself, and with STN_NO_EACH, which does not run such a function
#      through as a plain one, in debug and release;
#   2. and with STN_GEN_ALL as well, which keeps every local in the frame: the output must be
#      the one in its .out file each time;
#   3. compiled as C, both ways, with only the warnings for a variable read before it is
#      written: a local that a resume jumps past and then reads is one.
here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
starnite=${STARNITE:-"$root/_build/default/compiler/main.exe"}
cc=${CC:-cc}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
fail=0; pass=0
export STN_CHECK_UNIQUE=1
# each program is checked by a process of its own, one for each processor (JOBS), with the runtime
# compiled once for each set of flags (STN_RUNTIME_CACHE); the results are read back in order
jobs=${JOBS:-$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 2)}
export STN_RUNTIME_CACHE=${STN_RUNTIME_CACHE:-"$tmp/runtime"}
export here root starnite cc tmp
mkdir -p "$tmp/res"
cat > "$tmp/one.sh" <<'ONE'
f=$1
name=$(basename "$f" .stn)
tmp="$tmp/w.$name"; mkdir -p "$tmp"
{
    name=$(basename "$f" .stn)
    for mode in "" --release; do
        STN_NO_FUSE=1 "$starnite" run $mode "$f" < /dev/null > "$tmp/out" 2>&1; echo "exit $?" >> "$tmp/out"
        if cmp -s "$tmp/out" "$here/run/$name.out"; then echo pass
        else echo "FAIL yield/$name an iterator for every loop ${mode:-debug}"; diff "$here/run/$name.out" "$tmp/out" | head -10; echo FAILED; fi
        STN_NO_FUSE=1 STN_GEN_ALL=1 "$starnite" run $mode "$f" < /dev/null > "$tmp/out" 2>&1; echo "exit $?" >> "$tmp/out"
        if cmp -s "$tmp/out" "$here/run/$name.out"; then echo pass
        else echo "FAIL yield/$name every local in the frame ${mode:-debug}"; diff "$here/run/$name.out" "$tmp/out" | head -10; echo FAILED; fi
        STN_NO_EACH=1 "$starnite" run $mode "$f" < /dev/null > "$tmp/out" 2>&1; echo "exit $?" >> "$tmp/out"
        if cmp -s "$tmp/out" "$here/run/$name.out"; then echo pass
        else echo "FAIL yield/$name no function run through as a plain one ${mode:-debug}"; diff "$here/run/$name.out" "$tmp/out" | head -10; echo FAILED; fi
    done
    for fuse in "" 1; do
        STN_NO_FUSE=$fuse "$starnite" emit-c "$f" > "$tmp/$name.c" 2> "$tmp/err" || { echo "FAIL yield/$name emit-c"; head -5 "$tmp/err"; echo FAILED; continue; }
        "$cc" -std=c11 -O2 -fno-strict-aliasing -w -Wno-unknown-warning-option -Wuninitialized -Wmaybe-uninitialized -I"$root/runtime" -c "$tmp/$name.c" -o "$tmp/$name.o" 2> "$tmp/warn"
        if grep -q "uninitialized" "$tmp/warn"; then echo "FAIL yield/$name reads a local before it is written"; grep -A3 "uninitialized" "$tmp/warn" | head -12; echo FAILED
        else echo pass; fi
    done
} > "$tmp.res" 2>&1
mv "$tmp.res" "$(dirname "$tmp")/res/$name"
rm -rf "$tmp"
ONE
# A report is moved into place only when its worker has finished: a worker that failed to start,
# or was killed part way, leaves none, and that is a failure, as is xargs failing.
ls "$here"/run/yield_*.stn > "$tmp/list"
xargs -P "$jobs" -n 1 sh "$tmp/one.sh" < "$tmp/list" || { echo "FAIL the workers: xargs exited with status $?"; fail=$((fail + 1)); }
while read -r f; do
    name=$(basename "$f" .stn); r="$tmp/res/$name"
    if [ ! -f "$r" ]; then echo "FAIL yield/$name: no complete report (its worker did not finish)"; fail=$((fail + 1)); continue; fi
    grep -v '^pass$\|^FAILED$' "$r"
    pass=$((pass + $(grep -c '^pass$' "$r")))
    fail=$((fail + $(grep -c '^FAILED$' "$r")))
done < "$tmp/list"
echo "$pass passed, $fail failed"
[ "$fail" = 0 ]
