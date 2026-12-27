# Handoff

Where the work stands, for whoever picks it up next. The README says what the compiler does; this
file says what is open and how to work on it.

## State (2026-12-27)

- `main` has milestone 2 and milestone 3 so far: #41 (fixes), #40 (strings and data that stay,
  allocator passing) and #42 (arrays that grow on the value stack, security fixes), merged on
  2026-12-12; #43 (structs in arrays that stay, the stack-overflow trap for large frames), merged
  on 2026-12-15; #44 (data a function builds itself on the value stack) and #45 (the uniqueness
  check and loops written as functions), merged on 2026-12-27.
- `claude/starnite-next-z8fn0z` adds the region of a call (below), in its own pull request. Other
  milestones are being started on branches of their own from the same `main`.

## Building and testing

You need OCaml 4.14+, dune 3 and a C compiler (on Ubuntu: `apt-get install ocaml-nox ocaml-dune`).

```
dune build
SKIP_SELFTEST=1 tests/run.sh                        # the corpus with GCC
CC=clang CORPUS_C_ONLY=1 SKIP_SELFTEST=1 tests/run.sh
tests/deep.sh; tests/model.sh; tests/copies.sh; tests/yield.sh; tests/stack.sh; tests/portable.sh
tests/fuzz/campaign.sh --count 500
```

A new corpus program goes in `tests/run/NAME.stn`; its golden output is what the interpreter
prints, with `exit N` as the last line (`UPDATE=1 tests/run.sh` writes it). Do not rebuild the
compiler while a suite is running: the scripts call `_build/default/compiler/main.exe` each time.

## Code map (the parts milestone 3 touches)

- `compiler/escape.ml`: what stays (section 10.1). `walk` says which uses keep a value;
  `compute_arrays_in` picks the lets and vars placed off the heap; `pushes_safe` is the rule for
  arrays that grow; `compute_builders` is allocator passing (section 10.4).
- `compiler/cgen.ml`: `stmt_at` places them (search `Escape.array_grows`, `Escape.array_stays`,
  `Escape.region_let`, `Escape.string_stays`, `Escape.built_here`); `vs_grown` and `grows_on_vs` route pushes to
  `STN_VS_PUSH`; `emit_drops` puts the debug checks of grown arrays before the marks of their frame.
- `runtime/stn_runtime.{h,c}`: the value stack (`stn_vs_*`); a debug build poisons what a mark gives
  back (`stn_vs_poison`).

## Arrays that grow on the value stack

A `var xs = []` of count-free elements that is only pushed onto and read is made on the value
stack. The rule that keeps it sound: every push must find the array's own mark the innermost one
open, or a push could move the array into room another scope's mark gives back. `pushes_safe`
refuses a push in a block nested in the array's scope after a statement that opens a mark there,
and any push inside a comprehension. Openers in the array's own block are fine, because they are
given back with it; the debug check is ordered first for that reason. A loop over an iterator is
fine: functions that yield put nothing on the value stack. With `pushes_safe` turned off, a push
after an f-string `let` inside the loop crashes the program, so the rule is doing real work.

## Security review (2026-12-12)

A review of #41, #40 and #42 found three bugs, fixed on this branch with a test each:

- `m[k] op= v` on a map that a `lend mut` call lends made the call twice, so the second call could
  move what the first lent (use after free on main too). `map_assign` now finds the indexes on the
  way to the map once, and `stmt_at` makes the lending call once. Test: `map_assign_lend_once`.
- A closure or local function inside a builder counted its own `return`s as the builder's results,
  so it built cells in a region with no mark of its own, under whatever mark its caller held.
  `Escape.returned` leaves closure bodies out, and `closure` turns `region_entry` off. Test:
  `builder_local_fn`.
- A push in a later argument changed, in place, an array that grows on the value stack and that an
  earlier argument had read. `pushes_safe` now takes only a push that stands as a statement (or a
  branch of one). Test: `grow_push_in_args`.

## Structs in arrays that stay

`Escape.count_free` now takes a struct whose fields are all count-free (through generic arguments
and aliases, to a depth of 64), so arrays of such structs are placed like arrays of numbers.
A review found two things, both fixed: an element written through `mut` (`f(mut xs[i])`,
`ps[i].bump()`) now makes the array escape, as an assignment to the element does (before, an array
that is not counted was copied to the heap and leaked in release, and written in place in debug;
this was true of `Array[Int]` already); and `small_literal` bounds a literal by its elements' size
(`bytes_of`), not by 16 bytes each. A large struct in a function that recursed without end
crashed under clang -O0 and AddressSanitizer instead of trapping: the backend now passes
`-fstack-clash-protection` where the compiler takes it, and the runtime takes the top of the stack
from `__builtin_frame_address` (`trap_stack_overflow_large`). Variants (`DData`) are still left out: an inline data type of plain fields would be the next
widening, and a boxed one never can be.

## Data a function builds itself

`Escape.compute_arrays_in` now also takes a `let` of data the function builds with its own
constructors (`spine None`: what `fresh` takes, with no block on the way that opens the value
stack) and a `var` that starts as one and whose every assignment is whole and `spine (Some v)`:
the old value may be a field. `walk` lets such an assignment through (`rebuilding`, `rebuilt`);
any other use is judged as before. A `var` must also pass `assigns_safe`, the walk of
`pushes_safe` with a `looped` flag: no assignment after a nested block opened the value stack or
inside a comprehension, and inside a loop it was declared outside of, every new value must hold
the old one (`keeps`), or the value stack would grow by a cell a turn where the heap would not.
`cgen` builds the cells of each value given to such a name with `construct ~region` and the
`__in` copies of builders (see the second pass below), takes a mark at the `let` or `var`, and never counts such a cell
as unique, so no reuse token or in-place write can take one for a heap cell. `opens_vs` counts
these statements, by their form, for arrays that grow. Not taken: data that a non-builder
function rebuilds (`t = insert(t, x)`), where the old path would pile up on the value stack while
the heap reuses its cells in place; a `match` arm's part of the old value as a field (`t = Node(l, x)`);
comparing or printing such a value, which `walk` still counts as an escape, as for builders.

A review on 2026-12-20 found two places where another mark could sit above a value being built,
so that its cells were given back while it still held them; both crashed or read memory that had
been reused, in debug and release. A block inside the value whose statements put something on the
value stack (named arguments given out of order become such a block, holding each argument in a
let) passed `spine`, which looked only for data built here: it now refuses any statement that
`opens_vs` counts, and `opens_vs` moved into the same group of functions. And a `var` given a
builder's result, which is placed as data built here with a mark of its own, was not counted by
`opens_vs`, so `assigns_safe` and `pushes_safe` missed its mark: `opens_data` now counts it.
`tests/run/built_here_marks.stn` holds each case, and the fuzzer builds both (`u_pair`).

A second pass the same day found that the cells were chosen by where they are written
(`local_sites`, keyed by file, line and column, as builders' `region_sites` are). A constant of
the module is one expression used wherever it is named, and the default of a variant's field is
checked again, with its own place, at each use: once a name built here held one, every other use
of it, in any function, went on the value stack with no mark to answer for it, and a value kept
past its scope was overwritten. Cells are now chosen while the value is written: `stmt_at` gives
the expressions of the value (`Escape.spine_nodes`, by physical identity) to `expr`, which builds
one on the value stack only when it is reached from the value through others of them, and never
inside a statement of a block on the way. `tests/run/built_here_shared.stn` holds the cases, and
`tests/stack.sh` now checks which functions of `tests/run/built_here.stn` place cells and which do
not, since the corpus alone would pass a change that stopped placing anything.

## Uniqueness and loops written as functions

A loop over a function that yields from itself is written as a function of its own (`each_loop`),
which reaches the variables around it through their addresses and so moves none of them. Its
read-ahead (`u_scan` before `each_loop`) ran in the function around it, where they could move,
so `outer = Cons(x, outer)` left `outer` unique for the loop's code, which then shared it, and
the compiler's own check (`STN_CHECK_UNIQUE`) stopped the build. The read-ahead now pins the
variables the body names (`each_caught`) while it runs. No benchmark's C changed.
`tests/run/each_loop_unique.stn`.

## The region of a call (this branch)

`Escape.region_vars`: an array that grows or a var of data built here that passes every check of
the value stack but the order of marks (`pushes_safe ~marks:false`, `assigns_safe ~marks:false`)
goes in the region of the call when `region_home` holds (declared outside every loop, closure and
local function; pushed and assigned only in the function's own code, not a closure's or the body
of a loop over an iterator, which `each_loop` may write as a function of its own), the function
is not in a cycle of named calls (`compute_recursive`), and, for data, no value given to it calls a
builder (whose `__in` copy builds on the value stack). `cgen` declares `stn_region _rg = { 0 }`
at the start of a function that has such a var (`uses_region`, `region_active`), owned by its
outermost frame as `__region`, so every exit releases it; a closure's code sets `region_active`
false. Arrays: `stn_rg_array_new`, `STN_RG_PUSH` (`rg_grown`, `grows_in_region`). Data: the spine
of `stmt_at` with `spine_rg`, and `construct ~where:"&_rg"`. The runtime (`stn_rg_*`) has blocks of
1 KiB doubling to 64 KiB, larger ones on a list apart, and a cache of up to 1 MiB of blocks. `tests/run/call_region.stn`; `tests/stack.sh` checks which functions have a region.

Found while measuring, and fixed in the runtime: `stn_show_i64` and `stn_show_u64` called
`snprintf` (now `stn_digits`, two digits at a time: the region benchmark went from 16.2 to 5.3
microseconds a number); `stn_vs_unwind` gave back the only block when a mark taken on an empty
value stack was released, so every turn of a loop that was its only user took the slow path twice
(the first block is now kept, and the exit check of a debug build allows it, empty). In `cgen`, the
old value of a var built here is no longer counted when it becomes a field of the new one or
released when it is replaced (`built_var`): it is never counted.

A review on 2026-12-27 (two passes, no memory-safety bug) found two costs, both fixed:
`compute_recursive` followed only named calls, so a function that called itself through a trait's
method or a function value held a region in every open call (40 MB where the heap took 11 at a
depth of 30,000); it now follows trait methods to every impl (a default method to any function)
and a call of a function value to every function named as a value or holding a closure. And an
array that grew past 64 KiB, in a region or on the value stack, kept every copy it grew out of to
the end of its scope (2.7 times the memory of the heap): both now give such an array a block of
its own on a list apart (`big`), which it grows in with `realloc`. Marks of the value stack count
that list (`nbig`), since `realloc` may move a block, and the `for` loop over an array that grows
off the heap reads each element from where the array is now (`moving` in `loop_over`), since a push
in the body may move it. Also: `stn_vs_str_concat_n` joins a short string without counting its
parts a second time.

## Next work

1. The `where` argument of section 10.4 for builders' `__in` copies, so that a value that calls a
   builder can go in the caller's region; with it, possibly data a non-builder rebuilds, if the
   garbage it leaves can be bounded.
2. Milestone 4 and the later milestones, which are being started on branches of their own.

## Open decisions for the owner

- None. #41 to #45 were merged after review; merging later work is still the owner's
  call.
