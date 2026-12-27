# The native backend

Milestone 12 (spec sections 11.7 and 11.8, gates in 21.5): machine code from the compiler itself.
This file says what is there, what it rests on, how to test and measure it, and what is left.

```
starnite build --release --native prog.stn        # or STN_BACKEND=native for every build
```

The backend is asked for; the C backend is still what a build uses by default. It makes x86-64
code for Linux. The C compiler is still needed for two things: it compiles the runtime
(`runtime/stn_runtime.c`, once, into the runtime cache) and it links.

## What it reads

The spec has the native backend read Counted Core. The bootstrap compiler has no such form:
`cgen.ml` writes C from the typed tree in one step. So the backend reads the C that `cgen.ml`
writes, with the runtime's header, and that C is its Counted Core. This was the choice the spec
left open, and it is the one thing here most worth a second opinion:

- For: every decision cgen makes (what is counted, what stays, regions, fused loops, checks left
  out) reaches the native backend unchanged, and the two backends cannot drift apart. The whole
  corpus and the fuzzer test it from the first day. The runtime's inline functions are compiled
  by the backend too, so a count raised or a table looked up is inlined as it is in C.
- Against: the backend carries a reader of C (a preprocessor and a parser of the subset the
  compiler and the header use, about 2,000 lines), and facts the compiler knows but C cannot say
  (a value is unique, an index is in range) are lost on the way, as they are for GCC.

When the compiler has a Counted Core of its own, `lower.ml` is the one file to replace.

## The pipeline

| step | files in `compiler/native/` |
| --- | --- |
| C to a syntax tree | `cpp.ml` (preprocessor), `cparse.ml`, `cast.ml`, `prologue.h` (stands in for the C library's headers), `front.ml` |
| to the SSA form | `lower.ml` (types, layouts, the System V calling convention, static data), `ir.ml`, `ssa.ml` (locals into registers, structs taken apart) |
| passes | `pipeline.ml` (the order), `opt.ml` (folding, copies, branches, if-conversion), `inline.ml`, `gvn.ml` (value numbering, loads forwarded), `range.ml` (ranges: overflow checks and comparisons decided), `cfg.ml`, `fold.ml`, `verify.ml` |
| to x86-64 | `isel.ml` (selection, division by constants, block layout, out of SSA), `coalesce.ml` (copies merged, loads read in place), `regalloc.ml` (linear scan, frames), `mach.ml` |
| to an object | `x86.ml` (the encoder), `elf.ml`, `native.ml` (the driver) |

`backend.ml` calls `Stn_native.Native.compile` when `--native` or `STN_BACKEND=native` is given,
writes `main.o` and links it in place of the C file.

What the passes do, in the words of section 11.7's second step: inlining (callees first, again
when a call through a pointer turns out to be a known function); constant propagation through
branches; value numbering with store-to-load forwarding; dead code; scalar replacement of
structs; check elimination by ranges (a counter under `i < n` cannot overflow at `i + 1`, a
comparison a branch already decided); if-conversion to conditional moves; division and remainder
by constants without a division; rotations; loads from const data folded, which turns a call
through a known method table into a direct one; functions compiled for the constants every
caller passes; loops laid out with their test at the bottom; wide constants made once for a loop.
The SSE2 the runtime uses for tables and strings (`_mm_cmpeq_epi8` and four more) is a value type
of the form (`V128`), not a library call.

Not there yet from that list: loop-invariant code motion, strength reduction of induction
variables, unrolling, dead store elimination, tail calls. Also not there: shrink-wrapped frames,
jump tables for a `switch`, a function inlined into itself.

## Testing

```
tests/native.sh                    # everything below; NATIVE_QUICK=1 stops after the corpus
STN_BACKEND=native STN_NATIVE_VERIFY=1 STN_CHECK_UNIQUE=1 tests/fuzz/campaign.sh --count 300
```

- `tests/native/test_asm.ml`: every instruction form the encoder knows, through GNU as; the
  bytes and relocations must be the same. Objects are read by readelf and linked by ld, gcc and,
  where they are installed, clang and lld.
- `tests/native/test_cfront.ml`: the reader of C on small cases.
- `tests/native/c/*.c`: C programs compiled by the backend and by the C compiler, which must
  print the same: division by constants over a few hundred thousand values, ranges, SSE2.
- The corpus, debug and release, and the deep, copies, yield and stack suites, with
  `STN_NATIVE_VERIFY=1`: the verifier of the SSA form runs after every pass.
- The fuzzer's differential campaign with the backend in place of the C build.

CI runs all of it in the job `native`.

## Numbers (2026-12-27, one machine, 4 cores, GCC 13.3, rustc 1.100)

`bench/native.sh` builds every benchmark program both ways and runs each case: best wall time of
5, peak memory, build time, size of the executable. Over 81 cases the native build takes 1.06
times the C backend's time (geometric mean); the worst cases are 1.5 to 1.6 times (trees, the
`Deque` of the standard library, and iter3 on some runs), the best 0.71. Peak memory is the same to within 0.5 MiB in
every case but `write`, whose peak follows how fast its output is read. A build takes 0.06 to 0.16 s against 0.09 to 1.0 s (the runtime already cached), and
the executables are within 10% of each other in size (106 to 154 KiB against 106 to 165).

The gate programs of section 21.5, seconds, against C written for speed (`bench/run.sh`):

| | native | C backend | C -O2 | native / C |
| --- | --- | --- | --- | --- |
| centroid | 0.038 | 0.038 | 0.026 | 1.43 |
| nbody | 0.238 | 0.216 | 0.209 | 1.14 |
| spectral | 0.170 | 0.170 | 0.170 | 1.00 |
| mandelbrot | 0.231 | 0.202 | 0.215 | 1.08 |

The gate of step 2 is 1.3 times tuned C. Three of the four are inside it. centroid is not, on
either backend: what it loses is in the C that cgen writes, not in how it is compiled.

Against C and Rust on the repo's other comparisons (`STN_BACKEND=native bench/X/run.sh`):

| | native | C backend | C | Rust |
| --- | --- | --- | --- | --- |
| trees, ns per node | 6.12 | 4.05 | 14.61 | 32.95 |
| build, ns per number | 1015 | 746 | 1592 | 1870 |
| grow, ns per number | 326 | 321 | 322 | 389 |
| iter loop, ns per value | 0.27 | 0.33 | 0.40 | 0.33 |
| iter loop3 | 0.37 | 0.27 | 0.33 | 0.48 |
| closures arg, ns per call | 0.71 | 1.00 | | 1.02 |
| closures boxed | 0.80 | 0.91 | | 1.00 |
| closures each | 0.42 | 0.32 | | 0.42 |

Where the native backend is behind the C backend, and why as far as is known:

- Recursion (trees 1.5 times, build 1.37): GCC inlines a function into itself a level or two and
  sets up a frame only on the path that needs one.
- Iterators kept as iterators (`STN_NO_FUSE=1`, 1.2 against 0.56 ns per value): calls through
  a pointer to a function that keeps its state in memory. Not looked into further.
- A loop whose bound GCC learns from a string comparison (closures named and each, 1.3 times).
- loop3 and iter3 (1.3 to 1.6 times, and the figure moves from build to build): GCC unrolls and
  reduces the multiplication; how a short loop lies in memory matters too, and only loop tops
  are aligned here, to 16 bytes, where the C backend asks GCC for 64.

Not measured: anything on a second machine or a second processor family; compile time of large
programs (the largest here is 2,300 lines of C before the runtime's header); memory the compiler itself uses.

## What is left of the milestone

Section 11.7's order of work, and where this stands:

1. SSA form and verifier, x86-64 selection, linear scan, ELF and static linking on Linux. Done,
   but for the linker: objects are ELF, and `cc` links them. The gate (every test on both
   backends) holds.
2. The optimization passes but vectorization. About two thirds, listed above; the gate (1.3 times
   tuned C) holds for three of four gate programs.
3. ARM64, Mach-O, PE/COFF, the runtime rewritten in Starnite, DWARF and CodeView. Not started.
   The runtime in Starnite needs freestanding code (section 11.8).
4. The vectorizer and `Simd[T, N]`. Not started; `V128` in the form is where it would begin.

Section 11.8, freestanding targets: not started.

## Choices the spec left open

- What the backend reads (above).
- The backend is opt-in (`--native`), and the C backend stays the default until steps 2 and 3
  are done.
- A register that lives across a call is saved around the call when that is cheaper than a
  register the callee preserves; no register is kept for the frame pointer.
- Inlining takes a function of 25 instructions or fewer, 60 when the C says `inline`, and any
  marked always-inline; a caller grows by at most 40,000 instructions.
- A function is compiled for a constant argument only when every call passes it and nothing
  takes the function's address.
