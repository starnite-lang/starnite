#!/bin/sh
# SPDX-License-Identifier: GPL-3.0-or-later
# The native backend (section 11.7): x86-64 code and ELF objects from the compiler itself.
#   1. the encoder against GNU as, and the ELF writer against readelf, ld and the C compiler;
#   2. the reader of C on small cases;
#   3. C programs that go through the backend and through the C compiler, which must agree
#      (tests/native/c): division by constants, ranges, the SSE2 of the runtime;
#   4. the conformance corpus, debug and release, with the verifier of the SSA form on;
#   5. the other suites that build programs: deep, copies, yield, stack.
# NATIVE_QUICK=1 leaves out 5. Only on x86-64 Linux: elsewhere there is nothing to run.
here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
if [ "$(uname -s)-$(uname -m)" != "Linux-x86_64" ]; then echo "native backend: x86-64 Linux only, skipped"; exit 0; fi
build="$root/_build/default"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
fail=0
step() { # name, command...
    name=$1; shift
    if "$@" > "$tmp/log" 2>&1; then echo "ok   $name: $(tail -1 "$tmp/log")"
    else echo "FAIL $name"; tail -30 "$tmp/log"; fail=$((fail + 1)); fi
}
cd "$root" || exit 1
step "encoder and ELF" "$build/tests/native/test_asm.exe"
step "reader of C" "$build/tests/native/test_cfront.exe"
cc=${CC:-cc}
for src in "$here"/native/c/*.c; do
    name=$(basename "$src" .c)
    for opt in "" --debug; do
        if "$build/tests/native/ndev.exe" $opt -o "$tmp/$name.o" "$src" > "$tmp/log" 2>&1 \
            && $cc -o "$tmp/$name-native" "$tmp/$name.o" && $cc -O1 -msse2 -o "$tmp/$name-cc" "$src" 2>> "$tmp/log" \
            && [ "$("$tmp/$name-native")" = "$("$tmp/$name-cc")" ]; then echo "ok   c/$name${opt:+ unoptimized}"
        else echo "FAIL c/$name${opt:+ unoptimized}"; tail -5 "$tmp/log"; fail=$((fail + 1)); fi
    done
done
export STN_BACKEND=native STN_NATIVE_VERIFY=1
step "corpus" env CORPUS_C_ONLY=1 SKIP_SELFTEST=1 "$here/run.sh"
if [ -z "${NATIVE_QUICK:-}" ]; then
    step "constant stack" "$here/deep.sh"
    step "reporting copies" "$here/copies.sh"
    step "functions that yield" "$here/yield.sh"
    step "closures in the stack frame" "$here/stack.sh"
fi
if [ "$fail" -eq 0 ]; then echo "native backend: all passed"; else echo "native backend: $fail failed"; exit 1; fi
