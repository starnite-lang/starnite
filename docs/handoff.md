# Handoff

Where the work stands, for whoever picks it up next. The README says what the compiler does; this
file says what is open and how to work on it.

## State (2026-12-27)

- `main` has milestone 2 and milestone 3 so far: #41 (fixes), #40 (strings and data that stay,
  allocator passing) and #42 (arrays that grow on the value stack, security fixes), merged on
  2026-12-12; #43 (structs in arrays that stay, the stack-overflow trap for large frames), merged
  on 2026-12-15; #44 (data a function builds itself on the value stack, below) and #45 (the
  uniqueness check and loops written as functions, below), merged on 2026-12-27.
- `claude/starnite-next-z8fn0z` is where the next work starts, from that `main`.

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

## Milestone 4: resources, effects, foreign functions

Branch `claude/project-thread-ux1vfs`. The README says what a program can write; this is how it is built.

- **Resources, typestate and `with`** are a pass over the typed tree, `compiler/resource.ml`, which
  `main.ml` hooks in as `Typecheck.after_check`. A state is a type named `'X`, a change of state
  `'->[A, B]`; `unify` takes two states as equal, and the pass follows each resource in evaluation
  order (`Live`, `Moved`, `Maybe`), joins at branches and loops, and checks the points where a
  function can be left. It rewrites `with` into nodes the backends already have (cleanup before each
  way out, a `match try` for the failure path, a flag where the resource is consumed on some paths,
  a state variable where the cleanup differs by state), then erases every state to `Unit`. A program
  that declares no resource and no effect is not touched.
- **Effects** are evidence passing. An effect in an effect list is a marker type `!Name` among the
  errors; each operation is a function whose body calls a hidden parameter `__h$Effect$op`, which
  `call_sig` passes at every call of a function with the marker; a `handle` binds its arms as local
  functions under those names. An arm's `resume e` is its value; any other end is `fail` of a type
  made for that handle (`0Abort_...`), which the handle catches with a `match try`. A written `try`
  lets such a failure by: `cgen.ml` gives those error ids a bit (`abort_bit`) and tests it after the
  fail label (`pass_aborts`), and the interpreter re-raises. `resource.ml` counts a call that is
  handed a handler as a point of failure that a written `try` does not capture. `calls_param` in
  `cgen.ml` gives a function an instance for the handler it hands on.
- **Foreign functions**: `expand_externs` turns each declaration into a function whose body is
  `$extern(lib, symbol, parameters)`, a built-in call `extern@lib@symbol`. `extern_call` in `cgen.ml`
  declares the C function under an alias with the symbol's name as its assembler label, so that the
  declaration cannot disagree with a header, and `backend.ml` links `Types.extern_libs`. `Ptr[T]` and
  `CStr` are structs of the prelude (an address; a text ending in NUL); a call whose signature
  mentions `Ptr` is refused outside a `trusted fn`. The interpreter's stand-ins are `extern_emul`.
- New error codes: E0410 to E0415 and E0420 (resources), E0503, E0505 to E0507 (effects), E0901 to
  E0905 (foreign functions).
- Tests: ten programs in `tests/run` (`resource_*`, `effect_*`, `foreign_c_library`,
  `file_copy_with`), the rejection programs of those codes in `tests/errors`, and the fuzzer writes
  `with`, handles and seven new violations. `bench/m4/run.sh` has the costs.

## Next work

1. A region for a whole call (section 10.3), which the value stack's marks stand in for now; with
   it, possibly data a non-builder rebuilds, if the garbage it leaves can be bounded.
2. Then milestone 4 (resource types, typestate, `with`, effects and handlers, foreign functions).

## Open decisions for the owner

- None. #41 to #45 were merged after review; merging later work is still the owner's
  call.
