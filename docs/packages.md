# Packages

The package manager of section 3.8 of the specification, as far as milestone 10 can go on what
`main` has today. This file says what is built, how it is laid out, the choices the specification
left open, what was measured, and what waits on other milestones.

## What works

| Section | What | Where |
| --- | --- | --- |
| 3.8.1 | `starnite.toml`: `[package]`, `[dependencies]`, `[dev-dependencies]`, `[policy]`, `[grants]`, `[registries]`; versions, `path`, `git` with `rev`, `effects`, `trusted = "deny"`, `policy = "exempt"` | `pkg/manifest.ml`, `pkg/toml.ml` |
| 3.8.2 | Constraints and minimal version selection; one version per major version (per minor before 1.0); E1102 with each constraint and who imposed it | `pkg/semver.ml`, `pkg/resolve.ml` |
| 3.8.3 | `starnite.lock`: version, source, checksum, capability summary; `--locked`, `--offline`, `starnite vendor`; a checksum that does not match is a hard error (E1104) | `pkg/lockfile.ml`, `pkg/store.ml` |
| 3.8.4 | Capability summaries worked out by the compiler from the checked program, over exported functions, the methods of impls, and functions that hand back a function that performs `io`; the check on `update`, on a new indirect dependency, and on every build against what the lock records (E1110), with `used by:` chains; `--accept` records who and when; losing an effect is a note | `compiler/pkg_build.ml`, `pkg/caps.ml` |
| 3.8.1 | `effects` allow-lists (E1111) | `compiler/pkg_build.ml` (`after_check`) |
| 3.8.5 | A registry as a tree of files; `publish` builds with the lowest versions the manifest allows, runs the tests, uploads source only; the registry works the summary out again itself; the semantic-versioning check (E1112), including a new variant of a type that is not open, the type of a constant, a method a trait newly requires, and an impl removed; test requirements (E1114); `yank`; advisories, `audit` and W1120; a hash-chained log of every publish and yank, which `verify` checks with every checksum | `pkg/registry.ml`, `compiler/pkg_cmd.ml` |
| 3.8.1 | `[policy]`: every resolution holds each package to the bar (E1113), so raising the bar is checked against what is locked; an exemption is recorded in the lock | `compiler/pkg_build.ml` (`policy_check`) |
| 3.8.6 | `new`, `init`, `add`, `remove`, `update`, `tree [--why]`, `vendor`, `publish`, `yank`, `audit`, `verify`; also `deps` (section 18.5) and `fetch` | `compiler/pkg_cmd.ml` |
| 3.8.7 | Automated review, stage 1: the deterministic checks and anomaly scores, and the table that turns them into published, flagged, queued or quarantined | `compiler/pkg_cmd.ml` (`review`) |
| 7.5 | `[grants]` is read and checked: E1120 in a library, E1121 for an unknown key or a malformed entry | `pkg/manifest.ml` |

`starnite help packages` lists the commands. A file with no `starnite.toml` at or above it is
built exactly as before: the package code is not reached.

## Layout

- `pkg/` is a library (`stnpkg`) that needs nothing of the compiler: `sha256`, `gzip`, `tar`,
  `semver`, `toml`, `manifest`, `lockfile`, `caps`, `registry`, `store` (the cache), `resolve`,
  `fsutil`, `diag`.
- `compiler/pkg_build.ml` ties a build to its manifest: the lock, where each package's source is,
  what an import that names a package leads to, and the checks after type checking.
- `compiler/pkg_cmd.ml` has the commands and the registry's side of an upload.
- Shared files touched: `compiler/loader.ml` (one hook, `package_import`), `compiler/main.ml`
  (dispatch of the package commands, `--locked`, `--offline`, two calls in `front_end`, one error
  case), `compiler/dune` (the library), `.github/workflows/ci.yml` (one step), `README.md` and
  `docs/handoff.md` (a pointer each).

## Tests and benchmarks

```
tests/pkg.sh          # the commands on a registry in a temporary directory, and the library's tests
bench/pkg/run.sh      # time, memory and size on disk (PACKAGES=100 for a shorter run)
```

`tests/pkg.sh` runs `tests/pkg/unit.exe` (versions, TOML, manifests, lock files, the registry's
files and log, and resolution, whose properties are checked on 3000 random registries; then
140,000 damaged inputs that every reader must refuse with its own error; `STNPKG_FUZZ=40` runs
forty times as many) and `tests/pkg/codec.exe` (SHA-256, gzip and tar against `sha256sum`, `gzip`
and `tar`, in both directions, and on damaged streams). The red-team uploads of section 3.8.7
are the cases under "automated review" and "what the registry refuses" in `tests/pkg.sh`.

## Choices the specification left open

1. **A registry is a directory of static files**: a sparse index (`index/<ab>/<name>`, one line a
   version), archives and one `.meta` file a version, `advisories`, and `log`. Any server of
   static files could serve it. This starnite reads a registry only from a directory: there is
   no network client, and starnite.dev is not there to read. A default registry has to be named,
   under `[registries]`, in `STARNITE_REGISTRY`, or in `~/.config/starnite/config.toml`.
2. **The checksum is the SHA-256 of the archive before compression**, and the archive is a
   canonical tar: files only, sorted, no dates or owners. So the bytes are a function of the file
   tree, gzip is only how it travels, and `verify` can hash a tree in the cache or in `vendor/`
   again without a second copy of every archive. The cache keeps each tree once.
3. **What a package is made of**: `.stn`, `.toml`, `.md`, `.txt` and `.snap` files, and its
   licence and readme. Hidden files, `vendor/`, `starnite.lock` and anything else are left out
   by `publish` and refused by a registry, which also refuses a file that is not UTF-8 text.
4. **Imports**: `import json.value` is `value.stn` of the package `json`, and `import json` is its
   `json.stn`. A package names its own modules the same way (`import http.client`). The root
   package may still import a file next to the program, as a program with no manifest does; a
   dependency may not, and `publish` checks a package as the dependency it will be. One file
   imported under two names is an error.
5. **The lock is a floor.** With no lock, resolution is pure minimal version selection. With one,
   each version it records stays until `update` raises it to the newest version every constraint
   allows; the manifest is not rewritten. `add` with no version writes the newest one as the
   minimum.
6. **A version named on the way raises what it requires, as in Go, but cannot make a conflict**,
   since it is not in the build: E1102 is judged on the versions chosen.
7. **One name is one source in a build.** When the root names a `path` or `git` source for a
   package that others take from a registry, the root's wins.
8. **A capability is an effect that gives authority**: `io` (and its sub-effects when they
   arrive). The errors a function can fail with are part of its signature, which the
   semantic-versioning check covers. A path dependency has no summary in the lock, since its
   source is the user's own and changes under them.
9. **A registry version can gain an effect only across a breaking version**, because adding an
   effect to an exported function is itself E1112. E1110 between registry versions is therefore
   met when a manifest moves to a new major version, and between commits of a git dependency.
   The finer case of the specification (a function already `! io` that starts using `io.net`)
   needs the sub-effects of section 7.5.
10. **A library is a package with no `main.stn`**: that is what E1120 goes by.
11. **New error codes**, in the E11xx family: E1100 (a manifest, lock or registry file cannot be
    read), E1103 (no such package or version), E1104 (checksum mismatch), E1105 (`--locked` and
    the lock would change), E1106 (`--offline` or `vendor/`, and a package is not there), E1107
    (a path or git source cannot be used), E1108 (an upload refused for a reason with no code of
    its own), E1109 (not an archive a package can come in), E1115 (no registry of that name),
    E1116 (`trusted = "deny"` and trusted code).
12. **Review, stage 1**: a look-alike name is any name one edit from an existing one (there are
    no download counts to say "popular"); the scores are for a long run of text that reads as
    encoded data, a very long line, source more than four times the size of the version before,
    and new dependencies. Account age and owner changes need accounts.
13. **Who accepts or publishes** is `--as`, or the version-control identity, as for `rules.lock`.
    `SOURCE_DATE_EPOCH` fixes the date a tool writes.

14. **What a summary covers.** The method of an impl is in the summary whether or not anything
    is exported, under the name `module.Type.method`, since a trait value reaches it. A call
    through a trait counts the method of every impl of that trait: which one runs is settled by
    the value. A function whose result holds a function that performs `io` counts as performing
    it, since it hands its caller the means.
15. **What "the build reaches" means for E1110.** The functions of the root package and of its
    programs under `tests/`, `bench/` and `examples/`, and its `test` blocks. When those programs
    cannot be checked together with the rest, every function of the dependency counts. The same
    three directories of a dependency are its programs, not modules: nothing can import them,
    and they are outside what the semantic-versioning check compares.
16. **A git dependency cannot require a package by a path** (E1107), and its `starnite.toml` must
    be a file of its own, not a link: its manifest is someone else's, and a path in it would
    name a directory of the machine that builds.
17. **A quarantined version is never what the next upload is compared with**, so sending a
    refused upload again under the next version number is judged as the first one was.
18. **The tests of an archive made elsewhere are run only with `--run-tests`**, since a registry
    has no sandbox to run a stranger's code in yet. `publish` from a source tree always runs them.
19. **`tree --why` prints one line for each package that requires the one asked about**: the
    shortest way from the root to it. All the ways there are can be thousands in a tangled graph.
20. **A floor gives way to the manifest.** When a constraint the user writes asks for less than
    the lock records (a pin below it), the lock's version of that package is let go and the
    rest of the lock stays.

## What was measured

Run on the 4-core machine the work was done on, with `bench/pkg/run.sh`; times are single runs
measured from outside the process (`bench/pkg/measure.c`), memory is the most the process held.
The numbers of the last run are in the pull request that brought this file.

What the measurements changed:

- **Resolution** kept a list of every constraint it met and compared tuples of strings. On a
  registry of 20,000 packages of 20 versions, where 40 dependencies reach 36,000 packages, it
  took 8.0 s and 1.2 GB. It now keeps nothing while it walks, reads a package's index in
  place (only the version of each line, and the rest of the lines it looks into), and reads each
  different constraint once: 1.3 s and 263 MB for the same job.
- **Reading files** through channels cost a 64 KiB buffer each, counted against the collector:
  84 major collections for the 20,000 index files, 12 through file descriptors.
- **A registry version** had three small files beside its archive, each a whole disk block; it
  has one.
- **The source of a package is fetched when something imports it**, so a build never fetches what
  only tests use, and a file that imports no package pays for reading the lock and nothing else.
- **SHA-256** in OCaml hashed 156 MB/s; its block loop is now a C stub (`pkg/sha256_stubs.c`), at
  258 MB/s, where `sha256sum` as a whole command does 340.
- The TOML reader raised an exception of the standard library on a lone `_`; found by the
  damaged-input test. A table of very many keys was read in quadratic time, and a key of very
  many parts overflowed the stack; both found by review.

An independent review of the code after it was written found fourteen defects, two of them
serious (an effect reached through a trait method or a returned function escaped every
capability check; quarantine was passed by sending the same source again). Each is fixed and has
a test in `tests/pkg.sh` or `tests/pkg/unit.ml`.

Not measured: anything over a network (there is no client), and other package managers on the
same graph (no registry of theirs can be reached from here, and their index formats differ).
`tar`, `gzip` and `sha256sum` doing the same unpacking and hashing are the comparison.

## What waits, and on what

| Waits on | What |
| --- | --- |
| Milestone 4 (effects, section 7.5) | The I/O sub-effects in summaries and allow-lists (today a function either performs `io` or does not); W1122; enforcing `[grants]` at run time |
| Milestone 4 (`trusted fn`, `extern`) | Trusted functions and linked libraries in summaries: the fields, `starnite deps`, `trusted = "deny"` (E1116) and the publish requirements are wired and always empty |
| Milestone 4 (effects) | Flow summaries (which sources reach which sinks), and the behaviour-diff sandbox, which needs recording I/O handlers |
| The checker | Two major versions of one package in one build: the resolver and the lock keep them apart, `tree` shows both, and the build then says it is not supported, since modules are named by their path. E1101 comes with that |
| Coverage tooling | The registry recording line, branch and effect coverage and mutation score: `[policy]` reads the fields, nothing writes them yet; effect coverage (E1114) is checked only as "has tests" |
| A registry service | A network client, accounts and name ownership, signatures (Sigstore-style) and a public transparency log (the log here is a local chain of hashes), reviewers clearing a quarantine, advisories being published rather than written to a file |
| Not specified | Features: section 3.8.2 says they are additive and no section says how a manifest declares one |
