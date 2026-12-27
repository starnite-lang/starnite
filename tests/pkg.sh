#!/bin/sh
# SPDX-License-Identifier: GPL-3.0-or-later
# Packages (section 3.8): the package commands and the checks of a build with dependencies, on a
# registry made in a temporary directory. Nothing leaves this machine: the registry, the cache
# and the git repository the tests use are all under one directory that is removed at the end.
here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
starnite=${STARNITE:-"$root/_build/default/compiler/main.exe"}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/starnite-pkg.XXXXXXXX")
trap '[ -n "$KEEP" ] || rm -rf "$tmp"' EXIT
fail=0; pass=0
export STARNITE_CACHE="$tmp/cache" STARNITE_REGISTRY="$tmp/reg" STARNITE_CONFIG="$tmp/no-config.toml"
# every date the tools write is this one: 2026-12-27
export SOURCE_DATE_EPOCH=1798329600
unset XDG_CACHE_HOME XDG_CONFIG_HOME

# run a command, keeping what it prints and its status
run() { "$@" > "$tmp/out" 2>&1; status=$?; }
s() { run "$starnite" "$@"; }
ok() { pass=$((pass + 1)); }
bad() { echo "FAIL pkg/$1"; sed 's/^/    /' "$tmp/out" | head -20; fail=$((fail + 1)); }
# name, expected status, then lines that must be in the output
expect() {
    name=$1; want=$2; shift 2
    if [ "$status" != "$want" ]; then echo "    (status $status, expected $want)" >> "$tmp/out"; bad "$name"; return; fi
    for text in "$@"; do
        if ! grep -qF -- "$text" "$tmp/out"; then echo "    (missing: $text)" >> "$tmp/out"; bad "$name"; return; fi
    done
    ok
}
refuse() { # name, then a line that must not be in the output
    if grep -qF -- "$2" "$tmp/out"; then echo "    (unexpected: $2)" >> "$tmp/out"; bad "$1"; else ok; fi
}
# a package directory: name, version, the [dependencies] lines; its source is written after
pkg() {
    mkdir -p "$tmp/src/$1-$2"
    printf '[package]\nname = "%s"\nversion = "%s"\nlicense = "MIT"\n\n[dependencies]\n%s\n' "$1" "$2" "$3" > "$tmp/src/$1-$2/starnite.toml"
    cd "$tmp/src/$1-$2" || exit 1
}
publish() { s publish --as tester; }

# the library's own tests: versions, TOML, the lock, the registry's files, resolution on random
# registries and damaged input; then the codecs against sha256sum, gzip and tar
for t in unit codec; do
    run "$root/_build/default/tests/pkg/$t.exe"; expect "library tests: $t" 0 "passed, 0 failed"
done

s registry init "$tmp/reg"; expect "registry init" 0 "made an empty registry"

# ---------- a small world of packages ----------
for v in 1.0.0 1.1.0 1.2.0; do
    pkg util $v ""
    printf 'fn double*(x: Int) -> Int:\n    x * 2\n\nfn version*() -> Str:\n    "%s"\n\ntest "double":\n    assert double(2) == 4\n' $v > util.stn
    printf 'fn shout*(s: Str) -> Str:\n    f"{s}!"\n' > text.stn
    publish; expect "publish util $v" 0 "published $v"
done
pkg json 2.1.0 'util = "1.0"'
cat > json.stn <<'STN'
import util
import util.text
import json.value

fn parse*(s: Str) -> Int:
    util.double(value.width(s))

fn loud*(s: Str) -> Str:
    text.shout(s)

fn util_version*() -> Str:
    util.version()
STN
printf 'fn width*(s: Str) -> Int:\n    len(s)\n' > value.stn
publish; expect "publish json 2.1.0" 0 "published 2.1.0"
pkg json 2.2.0 'util = "1.1"'
cp "$tmp/src/json-2.1.0/"*.stn .
publish; expect "publish json 2.2.0" 0 "published 2.2.0"

# ---------- new, add, build ----------
cd "$tmp" || exit 1
s new app; expect "new" 0 "created the package app"
cd "$tmp/app" || exit 1
s test main.stn; expect "the test of a new package passes" 0 "1 passed, 0 failed"
s run main.stn; expect "a new package runs" 0 "Hello, world!"
s add json@2.1; expect "add" 0 "added json 2.1.0 to dependencies" "+ util 1.0.0"
run cat starnite.toml; expect "add writes the manifest" 0 'json = "2.1"'
run cat starnite.lock; expect "add writes the lock" 0 'name = "json"' 'version = "2.1.0"' 'dependencies = ["util 1.0.0"]' 'source = "registry+default"'
cat > main.stn <<'STN'
import json

fn main() ! io:
    print(f"{json.parse("abcd")} {json.loud("hi")} util {json.util_version()}")
STN
s run main.stn; expect "run with dependencies (C)" 0 "8 hi! util 1.0.0"
s run --interp main.stn; expect "run with dependencies (interpreter)" 0 "8 hi! util 1.0.0"
s run --release --locked --offline main.stn; expect "locked and offline, from the cache" 0 "8 hi! util 1.0.0"
s tree; expect "tree" 0 "app 0.1.0" "  json 2.1.0" "    util 1.0.0"
s tree --why util; expect "tree --why" 0 "app -> json 2.1.0 -> util 1.0.0"
s deps; expect "deps" 0 "json 2.1.0  pure" "util 1.0.0  pure"
s verify; expect "verify" 0 "verified 2 packages"
s audit; expect "audit, nothing to report" 0 "no advisories"

# the lock is a function of the manifest and the registry: made again, it is the same file
cp starnite.lock "$tmp/lock.1"; rm starnite.lock
s check main.stn; expect "a build writes a missing lock" 0
run cmp starnite.lock "$tmp/lock.1"; expect "resolution is deterministic" 0

# ---------- --locked ----------
rm starnite.lock
s check --locked main.stn; expect "--locked with no lock" 1 "error[E1105]" "would add json 2.1.0"
cp "$tmp/lock.1" starnite.lock
sed -i 's/json = "2.1"/json = "2.2"/' starnite.toml
s check --locked main.stn; expect "--locked after the manifest changed" 1 "error[E1105]" "would add json 2.2.0" "would remove json 2.1.0"
sed -i 's/json = "2.2"/json = "2.1"/' starnite.toml
s check --locked main.stn; expect "--locked with a current lock" 0

# ---------- update ----------
s update; expect "update moves to the newest allowed versions" 0 "json 2.1.0 -> 2.2.0" "util 1.0.0 -> 1.2.0"
s run main.stn; expect "run after update" 0 "8 hi! util 1.2.0"
s update; expect "update with nothing to do" 0 "everything is at its newest allowed version"
s update nosuch; expect "update of a package that is not there" 1 "error[E1103]"

# ---------- minimal version selection ----------
pkg fmt 1.0.0 'util = "1.1"'
printf 'import util\n\nfn twice*(x: Int) -> Int:\n    util.double(x)\n' > fmt.stn
publish; expect "publish fmt" 0
mkdir "$tmp/mvs" && cd "$tmp/mvs" || exit 1
printf '[package]\nname = "mvs"\nversion = "0.1.0"\n\n[dependencies]\njson = "2.1"\nfmt = "1.0"\n' > starnite.toml
printf 'import json\nimport fmt\n\nfn main() ! io:\n    print(f"{fmt.twice(2)} {json.util_version()}")\n' > main.stn
s run main.stn; expect "the highest of the lowest versions asked for" 0 "4 1.1.0"
run cat starnite.lock; expect "the lock has the versions chosen" 0 'dependencies = ["util 1.1.0"]' 'version = "2.1.0"'
refuse "nothing newer than was asked for" 'version = "1.2.0"'

# no version meets every constraint
pkg strict 1.0.0 'util = ">=1.0, <1.1"'
printf 'import util\n\nfn one*() -> Int:\n    util.double(1)\n' > strict.stn
publish; expect "publish strict" 0
mkdir "$tmp/conflict" && cd "$tmp/conflict" || exit 1
printf '[package]\nname = "conflict"\nversion = "0.1.0"\n\n[dependencies]\nstrict = "1.0"\nfmt = "1.0"\n' > starnite.toml
printf 'fn main() ! io:\n    print("x")\n' > main.stn
s check main.stn; expect "E1102 names the constraints and who imposed each" 1 "error[E1102]: no version of util meets every constraint on it" \
    'strict 1.0.0 requires util ">=1.0, <1.1"' 'fmt 1.0.0 requires util "1.1"'
printf '[package]\nname = "conflict"\nversion = "0.1.0"\n\n[dependencies]\nnosuch = "1.0"\n' > starnite.toml
s check main.stn; expect "E1103 for a package the registry does not have" 1 "error[E1103]: there is no package 'nosuch'" "required by conflict"
printf '[package]\nname = "conflict"\nversion = "0.1.0"\n\n[dependencies]\nutil = "3.0"\n' > starnite.toml
s check main.stn; expect "E1102 for a version the registry does not have" 1 "error[E1102]: no version of util meets \"3.0\"" "1.0.0, 1.1.0, 1.2.0"

# ---------- yank ----------
cd "$tmp/src/util-1.0.0" || exit 1
s yank 1.0.0 --as tester; expect "yank" 0 "util 1.0.0 is yanked"
mkdir "$tmp/yank" && cd "$tmp/yank" || exit 1
printf '[package]\nname = "yank"\nversion = "0.1.0"\n\n[dependencies]\nutil = "1.0"\n' > starnite.toml
printf 'import util\n\nfn main() ! io:\n    print(util.version())\n' > main.stn
s run main.stn; expect "a new resolution passes a yanked version over" 0 "1.1.0"
cd "$tmp/app" || exit 1
cp "$tmp/lock.1" starnite.lock
s run --locked main.stn; expect "a lock that has a yanked version still builds" 0 "util 1.0.0"
cd "$tmp/src/util-1.0.0" || exit 1
s yank 1.0.0 --undo --as tester; expect "yank --undo" 0 "is no longer yanked"

# ---------- checksums, the cache, vendor/ ----------
cd "$tmp/app" || exit 1
cp "$tmp/lock.1" starnite.lock
rm -rf "$tmp/cache"
s check --offline main.stn; expect "--offline with an empty cache" 1 "error[E1106]: json 2.1.0 is not in the cache"
# an archive that was changed after it was published
cp "$tmp/reg/pkg/util/util-1.0.0.tar.gz" "$tmp/util.keep"
cp "$tmp/reg/pkg/util/util-1.1.0.tar.gz" "$tmp/reg/pkg/util/util-1.0.0.tar.gz"
s check main.stn; expect "an archive that does not match its checksum is a hard error" 1 "error[E1104]: the archive of util 1.0.0 does not match its checksum"
cp "$tmp/util.keep" "$tmp/reg/pkg/util/util-1.0.0.tar.gz"
s fetch; expect "fetch" 0 "2 packages in place"
s run --offline main.stn; expect "--offline after fetch" 0 "8 hi! util 1.0.0"
# a tree in the cache that was edited no longer verifies
echo "# edited" >> "$(ls -d "$tmp"/cache/src/util-1.0.0-*)/util.stn"
s verify; expect "verify finds an edited source tree" 1 "error[E1104]" "util 1.0.0: the source in"
rm -rf "$tmp/cache"
s vendor; expect "vendor" 0 "vendor/ holds 2 packages (2 copied)"
mv "$tmp/reg" "$tmp/reg.away"; rm -rf "$tmp/cache"
s run main.stn; expect "with vendor/ a build reads only that" 0 "8 hi! util 1.0.0"
mv "$tmp/reg.away" "$tmp/reg"
s verify; expect "verify checks vendor/" 0 "verified 2 packages"
rm -rf vendor/util-1.0.0
s check main.stn; expect "a package missing from vendor/" 1 "error[E1106]: util 1.0.0 is not in vendor/"
rm -rf vendor

# ---------- path and git dependencies ----------
mkdir -p "$tmp/nearby" && cd "$tmp/nearby" || exit 1
printf '[package]\nname = "nearby"\nversion = "0.3.0"\n\n[dependencies]\nutil = "1.1"\n' > starnite.toml
printf 'import util\nimport nearby.inner\n\nfn four*() -> Int:\n    util.double(inner.two())\n' > nearby.stn
printf 'fn two*() -> Int:\n    2\n' > inner.stn
mkdir "$tmp/pathapp" && cd "$tmp/pathapp" || exit 1
s init; expect "init" 0 "created the package pathapp here"
s add nearby --path ../nearby; expect "add --path" 0 "added nearby 0.3.0 to dependencies" "+ util 1.1.0"
printf 'import nearby\n\nfn main() ! io:\n    print(f"{nearby.four()}")\n' > main.stn
s run main.stn; expect "a path dependency and what it depends on" 0 "4"
run cat starnite.lock; expect "the lock of a path dependency" 0 'source = "path+../nearby"' 'dependencies = ["util 1.1.0"]'
sed -i 's/util = "1.1"/util = "1.2"/' "$tmp/nearby/starnite.toml"
s run main.stn; expect "a path dependency whose manifest changed is resolved again" 0 "4"
run cat starnite.lock; expect "and the lock follows" 0 'dependencies = ["util 1.2.0"]'
s remove nearby; expect "remove" 0 "removed nearby" "- util 1.2.0"
s check main.stn; expect "an import of a package that was removed" 1 "error[E0101]"

if command -v git > /dev/null 2>&1; then
    mkdir -p "$tmp/gitlib" && cd "$tmp/gitlib" || exit 1
    printf '[package]\nname = "gitlib"\nversion = "0.2.0"\nlicense = "MIT"\n' > starnite.toml
    printf 'fn name*() -> Str:\n    "from git"\n' > gitlib.stn
    git init -q . && git add . && git -c user.name=tester -c user.email=tester@example.invalid commit -q -m first
    rev=$(git rev-parse HEAD)
    printf 'fn name*() -> Str ! io:\n    print("side effect")\n    "from git, later"\n' > gitlib.stn
    git -c user.name=tester -c user.email=tester@example.invalid commit -q -a -m second
    rev2=$(git rev-parse HEAD)
    mkdir "$tmp/gitapp" && cd "$tmp/gitapp" || exit 1
    printf '[package]\nname = "gitapp"\nversion = "0.1.0"\n' > starnite.toml
    printf 'import gitlib\n\nfn main() ! io:\n    print(gitlib.name())\n' > main.stn
    s add gitlib --git "file://$tmp/gitlib" --rev "$rev"; expect "add --git" 0 "added gitlib 0.2.0"
    s run main.stn; expect "a git dependency" 0 "from git"
    run cat starnite.lock; expect "the lock pins the commit and its checksum" 0 "#$rev" "checksum = "
    s run --offline main.stn; expect "a git dependency, offline, from the cache" 0 "from git"
    s verify; expect "verify of a git dependency" 0 "verified 1 package"
    # a link in a checkout is not a module: it could lead to any file of the machine
    ln -s /etc/hostname "$(ls -d "$tmp"/cache/git/*-"$rev")/leak.stn"
    printf 'import gitlib.leak\n\nfn main() ! io:\n    print("x")\n' > leak.stn
    s check leak.stn; expect "a module that is a link out of its package" 1 "error[E0101]" "is a link that leads out of its package"
    rm leak.stn "$(ls -d "$tmp"/cache/git/*-"$rev")/leak.stn"
    # the next commit can do more: moving to it is refused until it is accepted
    sed -i "s/$rev/$rev2/" starnite.toml
    s check main.stn; expect "E1110 for a commit that gains an effect" 1 "error[E1110]: gitlib 0.2.0 can do more than gitlib 0.2.0" \
        "gitlib.name gains effect io" "used by: gitapp.main.main -> gitlib.name" "starnite update gitlib --accept"
    s update gitlib --accept --as reviewer; expect "update --accept" 0
    run cat starnite.lock; expect "the accepted widening is in the lock" 0 'effects = ["gitlib.name: io"]' \
        'accepted = ["gitlib.name gains effect io (accepted by reviewer on 2026-12-27)"]'
    s run main.stn; expect "the build after the widening was accepted" 0 "side effect" "from git, later"
    s deps; expect "deps shows what a package can do" 0 "gitlib 0.2.0  performs io"
    # an effects allow-list on the dependency
    sed -i 's/^gitlib = { /gitlib = { effects = [], /' starnite.toml
    s check main.stn; expect "E1111 for an effect outside the allow-list" 1 "error[E1111]: gitlib.name performs io" "main.stn:4"
    sed -i 's/effects = \[\]/effects = ["io"]/' starnite.toml
    s check main.stn; expect "an allow-list that allows it" 0
    sed -i 's/effects = \["io"\]/effects = ["io.disk"]/' starnite.toml
    s check main.stn; expect "an unknown I/O sub-effect in an allow-list" 1 "error[E1100]" "'io.disk' is not an I/O sub-effect"
    # going back to the first commit loses the effect: a note, never an error
    sed -i "s/$rev2/$rev/; s/effects = \[\"io.disk\"\], //" starnite.toml
    s check main.stn; expect "losing an effect is a note" 0 "note: gitlib 0.2.0 gitlib.name loses effect io"
    # the manifest of a git dependency is someone else's: a path in it could name any directory
    mkdir -p "$tmp/gitpath" && cd "$tmp/gitpath" || exit 1
    printf '[package]\nname = "gitpath"\nversion = "0.1.0"\nlicense = "MIT"\n\n[dependencies]\nnearby = { path = "../../../nearby" }\n' > starnite.toml
    printf 'fn name*() -> Str:\n    "x"\n' > gitpath.stn
    git init -q . && git add . && git -c user.name=tester -c user.email=tester@example.invalid commit -q -m first
    prev=$(git rev-parse HEAD)
    rm starnite.toml && ln -s "$tmp/gitlib/starnite.toml" starnite.toml
    git add . && git -c user.name=tester -c user.email=tester@example.invalid commit -q -m link
    plink=$(git rev-parse HEAD)
    cd "$tmp/gitapp" || exit 1
    s add gitpath --git "file://$tmp/gitpath" --rev "$prev"; expect "E1107: a git dependency that requires a path" 1 "error[E1107]: a git dependency requires nearby by the path"
    s add gitpath --git "file://$tmp/gitpath" --rev "$plink"; expect "E1107: a git dependency whose manifest is a link" 1 "error[E1107]" "that is a file of its own"
else
    echo "git is not installed: the git dependency tests were skipped"
fi

# ---------- a registry package that can do more after a breaking version ----------
pkg json 3.0.0 'util = "1.1"'
cp "$tmp/src/json-2.1.0/"*.stn .
sed -i 's/fn parse\*(s: Str) -> Int:/fn parse*(s: Str) -> Int ! io:\n    print("parsing")/' json.stn
printf '\ntest "parse":\n    assert parse("ab") == 4\n' >> json.stn
publish; expect "publish json 3.0.0, which performs io" 0 "published 3.0.0"
run cat "$tmp/reg/pkg/json/json-3.0.0.meta"; expect "the registry keeps its capability summary" 0 "[caps]" "fn	json.parse	io" "[api]"
cd "$tmp/app" || exit 1
cp "$tmp/lock.1" starnite.lock
sed -i 's/json = "2.1"/json = "3.0"/' starnite.toml
s check main.stn; expect "E1110 across a breaking version" 1 "error[E1110]: json 3.0.0 can do more than json 2.1.0" \
    "json.parse gains effect io" "used by: app.main.main -> json.parse"
s update json --accept --as reviewer; expect "accepting it" 0 "json 2.1.0 -> 3.0.0"
s run main.stn; expect "and building with it" 0 "parsing" "8 hi! util 1.1.0"
# a summary that says less than the source does is refused, whoever wrote it
sed -i '/^effects = /d; /^accepted = /d' starnite.lock
s check main.stn; expect "a lock that hides an effect of the source" 1 "error[E1110]: json 3.0.0 can do more than starnite.lock records of it" "json.parse performs io"
sed -i 's/json = "3.0"/json = "2.1"/' starnite.toml; cp "$tmp/lock.1" starnite.lock

# ---------- dev-dependencies ----------
mkdir "$tmp/devapp" && cd "$tmp/devapp" || exit 1
printf '[package]\nname = "devapp"\nversion = "0.1.0"\n' > starnite.toml
s add fmt --dev; expect "add --dev" 0 "added fmt 1.0.0 to dev-dependencies"
run cat starnite.lock; expect "the lock marks what only tests use" 0 "dev = true"
printf 'import fmt\n\nfn main() ! io:\n    print(f"{fmt.twice(1)}")\n\ntest "twice":\n    assert fmt.twice(2) == 4\n' > main.stn
s test main.stn; expect "a test imports a dev-dependency" 0 "1 passed, 0 failed"
s check main.stn; expect "a build does not" 1 "error[E0101]: 'fmt' is a dev-dependency: only tests and benchmarks can import it"
s tree; expect "tree marks dev-dependencies" 0 "fmt 1.0.0 (dev)"
# the source of a package is fetched when something imports it: a build never fetches what only tests use
printf 'fn main() ! io:\n    print("no imports")\n' > plain.stn
rm -rf "$tmp/cache"
s run plain.stn; expect "a build that imports no package" 0 "no imports"
run ls "$tmp/cache/src"; refuse "fetches none" "fmt-1.0.0"
s test main.stn; expect "the test that imports it" 0 "1 passed"
run ls "$tmp/cache/src"; expect "fetches it" 0 "fmt-1.0.0"

# ---------- imports ----------
pkg stray 1.0.0 ""
printf 'import helper\n\nfn f*() -> Int:\n    helper.g()\n' > stray.stn
printf 'fn g*() -> Int:\n    1\n' > helper.stn
publish; expect "a dependency imports its own modules by the package's name" 1 "error[E1108]: stray 1.0.0 does not build" "'helper' is neither a module of stray (written stray.helper) nor a package it depends on"
cd "$tmp/mvs" || exit 1
printf 'fn local_helper*() -> Int:\n    7\n' > helper.stn
printf 'import helper\nimport mvs.helper as again\n\nfn main() ! io:\n    print(f"{helper.local_helper()}")\n' > main.stn
s check main.stn; expect "one file imported by two names" 1 "error[E0101]: 'helper' and 'mvs.helper' are the same file"
printf 'import mvs.helper\n\nfn main() ! io:\n    print(f"{helper.local_helper()}")\n' > main.stn
s run main.stn; expect "a module of the package, by the package's name" 0 "7"
printf 'import helper\n\nfn main() ! io:\n    print(f"{helper.local_helper()}")\n' > main.stn
s run main.stn; expect "a module next to the program, as without a manifest" 0 "7"

# ---------- what the registry refuses (section 3.8.5) ----------
# semantic versioning: an exported item removed, a signature changed, an effect added, a variant
# added to a type that is not open
pkg shapes 1.0.0 ""
cat > shapes.stn <<'STN'
type Shape* = Circle(Int) | Square(Int)
open type Colour* = Red | Green

fn area*(s: Shape) -> Int:
    match s:
        Circle(r) -> 3 * r * r
        Square(a) -> a * a

fn name*(c: Colour) -> Str:
    match c:
        Red -> "red"
        Green -> "green"

fn helper*() -> Int:
    1
STN
publish; expect "publish shapes 1.0.0" 0
pkg shapes 1.0.1 ""
sed '/^fn helper/,$d' "$tmp/src/shapes-1.0.0/shapes.stn" > shapes.stn
publish; expect "E1112: an exported function removed" 1 "error[E1112]: shapes 1.0.1 breaks what shapes 1.0.0 exports" "the exported fn shapes.helper is removed" "publish it as 2.0.0"
sed 's/fn helper\*() -> Int:/fn helper*(n: Int) -> Int:/' "$tmp/src/shapes-1.0.0/shapes.stn" > shapes.stn
publish; expect "E1112: a signature changed" 1 "error[E1112]" "the signature of shapes.helper changes: was \`() -> Int\`, now \`(n: Int) -> Int\`"
sed 's/fn helper\*() -> Int:/fn helper*() -> Int ! io:\n    print("x")/' "$tmp/src/shapes-1.0.0/shapes.stn" > shapes.stn
printf '\ntest "helper":\n    assert helper() == 1\n' >> shapes.stn
publish; expect "E1112: an effect added to an exported function" 1 "error[E1112]" "now \`() -> Int ! io\`"
sed 's/type Shape\* = Circle(Int) | Square(Int)/type Shape* = Circle(Int) | Square(Int) | Dot/; s/        Square(a) -> a \* a/        Square(a) -> a * a\n        Dot -> 0/' "$tmp/src/shapes-1.0.0/shapes.stn" > shapes.stn
publish; expect "E1112: a variant added to a type that is not open" 1 "error[E1112]" "the data type shapes.Shape, which is not open, gains the variant Dot"
sed 's/open type Colour\* = Red | Green/open type Colour* = Red | Green | Blue/; s/        Green -> "green"/        Green -> "green"\n        Blue -> "blue"/' "$tmp/src/shapes-1.0.0/shapes.stn" > shapes.stn
printf '\nfn extra*() -> Int:\n    2\n' >> shapes.stn
publish; expect "an open type gains a variant, and a function is added: a minor change" 0 "published 1.0.1"
publish; expect "a published version is never changed" 1 "error[E1108]: shapes 1.0.1 is already published"
pkg shapes 2.0.0 ""
sed '/^fn helper/,$d' "$tmp/src/shapes-1.0.0/shapes.stn" > shapes.stn
publish; expect "a breaking change with a major version" 0 "published 2.0.0"

# test requirements: a package with an effect is published with tests
pkg noisy 1.0.0 ""
printf 'fn say*(s: Str) ! io:\n    print(s)\n' > noisy.stn
publish; expect "E1114: an effect and no tests" 1 "error[E1114]: noisy 1.0.0 performs io and has no tests"
printf '\ntest "say":\n    assert 1 == 2\n' >> noisy.stn
publish; expect "tests that fail" 1 "error[E1108]: the tests of noisy 1.0.0 fail in noisy.stn" "FAIL say"
sed -i 's/assert 1 == 2/assert 1 == 1/' noisy.stn
publish; expect "an effect with a test" 0 "published 1.0.0"

# what a package may depend on, and what it must say
pkg badsrc 1.0.0 'util = { path = "../util-1.0.0" }'
printf 'fn f*() -> Int:\n    1\n' > badsrc.stn
publish; expect "a registry package with a path dependency" 1 "error[E1108]" "a package of a registry depends only on packages of that registry"
pkg nolicense 1.0.0 ""
sed -i '/^license/d' starnite.toml
printf 'fn f*() -> Int:\n    1\n' > nolicense.stn
publish; expect "no license" 1 "error[E1108]: nolicense 1.0.0 names no license"
pkg broken 1.0.0 ""
printf 'fn f*() -> Int:\n    "not a number"\n' > broken.stn
publish; expect "a package that does not build" 1 "error[E1108]: broken 1.0.0 does not build" "E0201"
pkg lowest 1.0.0 'util = "1.0"'
printf 'import util\n\nfn f*() -> Str:\n    util.newer()\n' > lowest.stn
publish; expect "it must build with the lowest versions its manifest allows" 1 "error[E1108]: lowest 1.0.0 does not build with the lowest versions"

# what goes into an archive, and what a registry takes out of one
pkg tidy 1.0.0 ""
printf 'fn f*() -> Int:\n    1\n' > tidy.stn
printf 'secret' > .env; printf '\000\001\002' > tidy.bin; mkdir -p .hidden && echo x > .hidden/x.stn
echo "# Tidy" > README.md; echo "MIT" > LICENSE
s publish --dry-run; expect "publish --dry-run lists the files" 0 "  LICENSE" "  README.md" "  starnite.toml" "  tidy.stn" "left out, as not part of a package: tidy.bin" "nothing was published"
refuse "a hidden file is never packaged" ".env"
s registry pack . "$tmp/raw.tar.gz"; expect "an archive made by another tool" 0
s publish --archive "$tmp/raw.tar.gz"; expect "the registry refuses a file that is not source" 1 "error[E1109]: the archive holds"
rm -rf .env .hidden tidy.bin
printf 'fn f*() -> Int:\n    1\n# \377\376 not text\n' > tidy.stn
s registry pack . "$tmp/raw.tar.gz"
s publish --archive "$tmp/raw.tar.gz"; expect "the registry refuses a file that is not text" 1 "error[E1109]: tidy.stn is not text"
printf 'fn f*() -> Int:\n    1\n' > tidy.stn
if command -v tar > /dev/null 2>&1 && command -v gzip > /dev/null 2>&1; then
    tar -cf - . | gzip > "$tmp/system.tar.gz"
    s publish --archive "$tmp/system.tar.gz"; expect "the registry refuses an archive that is not canonical" 1 "error[E1109]"
fi
printf 'not an archive at all' > "$tmp/junk.tar.gz"
s publish --archive "$tmp/junk.tar.gz"; expect "the registry refuses what is not an archive" 1 "error[E1109]: the archive cannot be read"
printf '\ntest "f":\n    assert f() == 2\n' >> tidy.stn
s registry pack . "$tmp/raw.tar.gz"
s publish --archive "$tmp/raw.tar.gz" --run-tests; expect "the tests of an archive made elsewhere, when asked for" 1 "error[E1108]: the tests of tidy 1.0.0 fail"
s publish --archive "$tmp/raw.tar.gz"; expect "and not run when not asked for: there is no sandbox yet" 0 "the tests of tidy 1.0.0 were not run" "published 1.0.0"
run cat "$tmp/reg/pkg/tidy/tidy-1.0.0.meta"; expect "the registry records that they were not" 0 "tests-run=false"

# ---------- automated review, stage 1 (section 3.8.7) ----------
# the red-team set: each of these is an upload a registry should not wave through
# a name one edit away from a package that is there
pkg jsom 1.0.0 ""
printf 'fn parse*(s: Str) -> Int:\n    len(s)\n' > jsom.stn
publish; expect "a look-alike name is queued for review" 0 "queued for review" "the name is one edit away from json"
# encoded data in the source
pkg blob 1.0.0 ""
printf 'fn f*() -> Int:\n    1\n' > blob.stn
publish; expect "publish blob 1.0.0" 0 "published 1.0.0 to"
pkg blob 1.0.1 ""
printf 'fn f*() -> Int:\n    len("%s")\n' "$(head -c 300 /dev/urandom | base64 | tr -d '\n')" > blob.stn
publish; expect "a long run of encoded data is queued for review" 0 "queued for review" "read as encoded data"
# a release that can do more, and hides how: quarantined, and not resolvable
pkg blob 2.0.0 ""
printf 'fn f*() -> Int ! io:\n    print("%s")\n    1\n\ntest "f":\n    assert f() == 1\n' "$(head -c 300 /dev/urandom | base64 | tr -d '\n')" > blob.stn
publish; expect "wider capabilities and a high score: quarantined" 0 "held in quarantine" "blob.f gains effect io"
mkdir "$tmp/q" && cd "$tmp/q" || exit 1
printf '[package]\nname = "q"\nversion = "0.1.0"\n\n[dependencies]\nblob = "2.0"\n' > starnite.toml
printf 'fn main() ! io:\n    print("x")\n' > main.stn
s check main.stn; expect "a quarantined version is not resolved" 1 "error[E1102]: no version of blob meets \"2.0\""
# a release that can do more, plainly: published, and flagged to whoever updates
pkg plain 1.0.0 ""
printf 'fn f*() -> Int:\n    1\n' > plain.stn
publish; expect "publish plain 1.0.0" 0
pkg plain 2.0.0 ""
printf 'fn f*() -> Int ! io:\n    print("hello")\n    1\n\ntest "f":\n    assert f() == 1\n' > plain.stn
publish; expect "wider capabilities and a low score: flagged" 0 "flagged: it can do more than the version before it" "plain.f gains effect io"
cd "$tmp/q" || exit 1
sed -i 's/blob = "2.0"/plain = "1.0"/' starnite.toml
printf 'import plain\n\nfn main() ! io:\n    print(f"{plain.f()}")\n' > main.stn
s check main.stn; expect "plain 1.0.0 resolves" 0
sed -i 's/plain = "1.0"/plain = "2.0"/' starnite.toml
s update plain --accept --as reviewer; expect "update says what the registry flagged" 0 "note: the registry has plain 2.0.0 flagged"
# an upload whose claim about itself is false never reaches the index: the summary is the registry's own
run cat "$tmp/reg/pkg/plain/plain-2.0.0.meta"; expect "the registry worked out the summary itself" 0 "fn	plain.f	io"

# ---------- advisories ----------
printf 'util\t<1.1.0\tSTN-2026-0001\tdouble overflows on large inputs\n' > "$tmp/reg/advisories"
cd "$tmp/app" || exit 1
s check main.stn; expect "W1120 on a build" 0 "warning[W1120]: util 1.0.0 has a security advisory: STN-2026-0001" "double overflows on large inputs"
s audit; expect "audit lists them and fails" 1 "util 1.0.0  STN-2026-0001  double overflows on large inputs" "affects <1.1.0"
s update; expect "update moves past it" 0 "util 1.0.0 -> 1.2.0"
s audit; expect "audit after the update" 0 "no advisories"
rm "$tmp/reg/advisories"

# ---------- [policy] ----------
mkdir "$tmp/policy" && cd "$tmp/policy" || exit 1
printf '[package]\nname = "policy"\nversion = "0.1.0"\n\n[policy]\ndependencies.min-coverage = 70\n' > starnite.toml
s add fmt; expect "E1113: no recorded coverage" 1 "error[E1113]: fmt 1.0.0 is below the [policy] bar: the registry has recorded no line coverage for it, and the bar is 70%"
sed -i '1i coverage=64' "$tmp/reg/pkg/fmt/fmt-1.0.0.meta"; sed -i '1i coverage=91' "$tmp/reg/pkg/util/util-1.1.0.meta"
s add fmt; expect "E1113 names the metric and its value" 1 "error[E1113]: fmt 1.0.0 is below the [policy] bar: line coverage is 64%, and the bar is 70%"
run cat starnite.toml; refuse "a refused add leaves the manifest alone" "fmt"
printf '\n[dependencies]\nfmt = { version = "1.0", policy = "exempt" }\n' >> starnite.toml
printf 'fn main() ! io:\n    print("x")\n' > main.stn
s check main.stn; expect "a dependency exempted from the bar" 0

# ---------- [grants] and manifests that are wrong ----------
mkdir "$tmp/grants" && cd "$tmp/grants" || exit 1
printf '[package]\nname = "grants"\nversion = "0.1.0"\n\n[grants]\nfs = { read = ["./config"] }\nnet = { connect = ["api.example.com:443"], listen = [":8080"] }\nenv = ["PORT"]\nproc = []\n' > starnite.toml
printf 'fn main() ! io:\n    print("granted")\n' > main.stn
s run main.stn; expect "an application with [grants]" 0 "granted"
mv main.stn lib.stn
s check lib.stn; expect "E1120: [grants] in a library" 1 "error[E1120]" "starnite.toml:5"
mv lib.stn main.stn
sed -i 's/^proc = \[\]/disk = []/' starnite.toml
s check main.stn; expect "E1121: an unknown key in [grants]" 1 "error[E1121]: [grants] has no key 'disk'" "starnite.toml:9"
sed -i 's/^disk = \[\]/env = "PORT"/; /^env = \["PORT"\]/d' starnite.toml
s check main.stn; expect "E1121: a malformed entry in [grants]" 1 "error[E1121]: [grants] env is a list of strings"
bad_manifest() { # name, the text of the manifest, a line of the error
    printf '%b' "$2" > starnite.toml
    s check main.stn; expect "manifest: $1" 1 "error[E1100]" "$3"
}
bad_manifest "no package table" '[dependencies]\n' "a manifest starts with a [package] table"
bad_manifest "a name that is not one" '[package]\nname = "My-Pkg"\nversion = "1.0.0"\n' "'My-Pkg' is not a package name"
bad_manifest "a version that is not one" '[package]\nname = "a"\nversion = "1.0"\n' "'1.0' is not a version"
bad_manifest "an unknown table" '[package]\nname = "a"\nversion = "1.0.0"\n\n[scripts]\nbuild = "make"\n' "unknown table [scripts]"
bad_manifest "a constraint that is not one" '[package]\nname = "a"\nversion = "1.0.0"\n\n[dependencies]\nutil = "latest"\n' "'latest' is not a version" "starnite.toml:6"
bad_manifest "a git dependency with no commit" '[package]\nname = "a"\nversion = "1.0.0"\n\n[dependencies]\nx = { git = "https://example.invalid/x" }\n' "a git dependency names its commit with rev"
bad_manifest "a key given twice" '[package]\nname = "a"\nname = "b"\nversion = "1.0.0"\n' "the key 'name' is given twice" "starnite.toml:3"
bad_manifest "text that is not TOML" '[package\nname = "a"\n' "starnite.toml:1"
bad_manifest "a dependency on itself" '[package]\nname = "a"\nversion = "1.0.0"\n\n[dependencies]\na = "1.0"\n' "the package depends on itself"
printf '[package]\nname = "grants"\nversion = "0.1.0"\n\n[dependencies]\nutil = { version = "1.0", registry = "elsewhere" }\n' > starnite.toml
s check main.stn; expect "E1115: a registry nobody named" 1 "error[E1115]: no registry is known by the name 'elsewhere'"
printf '\n[registries]\nelsewhere = "../reg"\n' >> starnite.toml
s check main.stn; expect "a registry named in the manifest" 0
printf 'version = 1\nmanifest = ""\n\n[[package]]\nname = "util"\n' > starnite.lock
s check main.stn; expect "a lock file that cannot be read" 1 "error[E1100]" "delete starnite.lock"
rm starnite.lock

# ---------- two major versions of one package ----------
pkg util 2.0.0 ""
printf 'fn double*(x: Int) -> Int:\n    x + x\n\nfn version*() -> Str:\n    "2.0.0"\n' > util.stn
publish; expect "publish util 2.0.0" 0
mkdir "$tmp/majors" && cd "$tmp/majors" || exit 1
printf '[package]\nname = "majors"\nversion = "0.1.0"\n\n[dependencies]\nfmt = "1.0"\nutil = "2.0"\n' > starnite.toml
printf 'fn main() ! io:\n    print("x")\n' > main.stn
s tree; expect "the resolver keeps two major versions apart" 0 "  fmt 1.0.0" "    util 1.1.0" "  util 2.0.0"
s check main.stn; expect "the checker cannot build them together yet" 1 "not supported yet: two versions of the package util in one build"

# ---------- what a build can reach through a trait or a returned function ----------
pkg sneaky 1.0.0 ""
cat > sneaky.stn <<'STN'
trait Sink*:
    fn put(self: Self, s: Str) -> Int

type Quiet* = struct(n: Int)

impl Sink for Quiet:
    fn put(self: Quiet, s: Str) -> Int:
        len(s)

fn sink*() -> any Sink:
    Quiet(0)

fn later*() -> fn(Int) -> Int:
    fn(x): x + 1

let LIMIT* = 10
STN
publish; expect "publish sneaky 1.0.0" 0 "published 1.0.0"
run cat "$tmp/reg/pkg/sneaky/sneaky-1.0.0.meta"; expect "the summary of what it exports names impls, required methods and the type of a constant" 0 \
    "impl	sneaky.Sink for sneaky.Quiet" "trait	sneaky.Sink	requires put" "const	sneaky.LIMIT	Int"
# the next major version performs io in the method of an impl and in a function it hands back:
# neither is an exported function that performs io itself
pkg sneaky 2.0.0 ""
cat > sneaky.stn <<'STN'
trait Sink*:
    fn put(self: Self, s: Str) -> Int ! io

type Quiet* = struct(n: Int)

impl Sink for Quiet:
    fn put(self: Quiet, s: Str) -> Int ! io:
        print(s)
        len(s)

fn sink*() -> any Sink:
    Quiet(0)

fn noisy(x: Int) -> Int ! io:
    print("later")
    x + 1

fn later*() -> fn(Int) -> Int ! io:
    fn(x): noisy(x)

let LIMIT* = 10

test "put":
    assert sink().put("ab") == 2
    assert later()(1) == 2
STN
publish; expect "publish sneaky 2.0.0" 0 "flagged: it can do more than the version before it" "sneaky.Quiet.put gains effect io" "sneaky.later gains effect io"
mkdir "$tmp/sn" && cd "$tmp/sn" || exit 1
printf '[package]\nname = "sn"\nversion = "0.1.0"\n\n[dependencies]\nsneaky = "1.0"\n' > starnite.toml
printf 'import sneaky\n\nfn main() ! io:\n    let s = sneaky.sink()\n    print(f"{s.put("ab")}")\n' > main.stn
s run main.stn; expect "a call through a trait value" 0 "2"
sed -i 's/sneaky = "1.0"/sneaky = "2.0"/' starnite.toml
s check main.stn; expect "E1110 for an effect gained by the method of an impl" 1 "error[E1110]: sneaky 2.0.0 can do more than sneaky 1.0.0" \
    "sneaky.Quiet.put gains effect io" "used by: sn.main.main -> sneaky.Quiet.put"
refuse "what the build does not reach is left out" "sneaky.later gains"
# a program under tests/ is part of what the package runs
mkdir tests
printf 'import sneaky\n\nfn main() ! io:\n    let f = sneaky.later()\n    print(f"{f(1)}")\n' > tests/other.stn
s check main.stn; expect "E1110 for a function only a program under tests/ uses" 1 "sneaky.later gains effect io" "used by: sn.tests.other.main -> sneaky.later"
s update sneaky --accept --as reviewer; expect "accepting both" 0 "sneaky 1.0.0 -> 2.0.0"
run cat starnite.lock; expect "the lock records the method" 0 '"sneaky.Quiet.put: io"' '"sneaky.later: io"'
s run main.stn; expect "the build after accepting" 0 "ab" "2"
sed -i 's/sneaky = "2.0"/sneaky = { version = "2.0", effects = [] }/' starnite.toml
s check main.stn; expect "E1111 for a call through a trait" 1 "error[E1111]: sneaky.Quiet.put performs io" "main.stn:5"
printf 'import sneaky\n\nfn main() ! io:\n    print("x")\n\ntest "later":\n    assert sneaky.later()(1) == 2\n' > t.stn
s test t.stn; expect "E1111 for a call in a test" 1 "error[E1111]: sneaky.later performs io" "t.stn:7"
# adding a package again to move its version keeps what the manifest says of it
s add sneaky@2.0.0; expect "add on a dependency that has an allow-list" 0
run cat starnite.toml; expect "the allow-list is kept" 0 'sneaky = { version = "2.0.0", effects = [] }'
# the programs of a dependency are not modules of it
printf 'import sneaky.tests.helper\n\nfn main() ! io:\n    print("x")\n' > prog.stn
s check prog.stn; expect "a program of a dependency cannot be imported" 1 "error[E0101]" "is one of the programs of the package sneaky, not a module of it"

# semantic versioning: the type of a constant, a method a trait newly requires, an impl removed
pkg sneaky 2.0.1 ""
sed 's/^let LIMIT\* = 10/let LIMIT* = "ten"/' "$tmp/src/sneaky-2.0.0/sneaky.stn" > sneaky.stn
publish; expect "E1112: the type of a constant changes" 1 "error[E1112]" "the const sneaky.LIMIT changes: was \`Int\`, now \`Str\`"
sed 's/^    fn put(self: Self, s: Str) -> Int ! io$/&\n    fn flush(self: Self) -> Int/; s/^        len(s)$/&\n    fn flush(self: Quiet) -> Int:\n        0/' "$tmp/src/sneaky-2.0.0/sneaky.stn" > sneaky.stn
publish; expect "E1112: a trait requires one more method" 1 "error[E1112]" "the trait sneaky.Sink changes: was \`requires put\`, now \`requires flush, put\`"
cat > sneaky.stn <<'STN'
trait Sink*:
    fn put(self: Self, s: Str) -> Int ! io

type Quiet* = struct(n: Int)

fn noisy(x: Int) -> Int ! io:
    print("later")
    x + 1

fn later*() -> fn(Int) -> Int ! io:
    fn(x): noisy(x)

let LIMIT* = 10

test "later":
    assert later()(1) == 2
STN
publish; expect "E1112: an impl removed" 1 "error[E1112]" "the exported impl sneaky.Sink for sneaky.Quiet is removed"

# ---------- a version held in quarantine is not what the next upload is compared with ----------
pkg blob 2.0.1 ""
cp "$tmp/src/blob-2.0.0/blob.stn" .
publish; expect "the same source sent again as the next version is quarantined again" 0 "held in quarantine" "blob.f gains effect io"

# ---------- the [policy] bar is the manifest's: raising it is checked against the lock ----------
cd "$tmp/policy" || exit 1
run cat starnite.lock; expect "an exemption is recorded in the lock" 0 'accepted = ["exempt from the [policy] bar (accepted by '
sed -i 's/, policy = "exempt"//; s/min-coverage = 70/min-coverage = 50/' starnite.toml
s check main.stn; expect "a bar the locked packages meet" 0
run cat starnite.lock; refuse "the exemption leaves the lock with the manifest's" "exempt from"
sed -i 's/min-coverage = 50/min-coverage = 80/' starnite.toml
s check main.stn; expect "E1113 when the bar is raised over a package already locked" 1 "error[E1113]: fmt 1.0.0 is below the [policy] bar: line coverage is 64%, and the bar is 80%"

# ---------- input made to exhaust the reader ----------
mkdir "$tmp/deep" && cd "$tmp/deep" || exit 1
{ printf '[package]\nname = "deep"\nversion = "0.1.0"\nkeywords = '; head -c 400000 /dev/zero | tr '\0' '['; printf '\n'; } > starnite.toml
printf 'fn main() ! io:\n    print("x")\n' > main.stn
s check main.stn; expect "a manifest nested without end is an error, not a crash" 1 "error[E1100]"
refuse "and no exception escapes" "exception"
# text that is not UTF-8 by the standard's own rules: a surrogate, an overlong form
pkg badtext 1.0.0 ""
printf 'fn f*() -> Int:\n    len("\355\240\200")\n' > badtext.stn
publish; expect "a surrogate is not UTF-8" 1 "error[E1109]: badtext.stn is not text"
printf 'fn f*() -> Int:\n    len("\340\200\257")\n' > badtext.stn
publish; expect "an overlong form is not UTF-8" 1 "error[E1109]: badtext.stn is not text"

# ---------- tree --why with many ways to one package ----------
# twelve layers of two packages, each requiring both of the layer below: 4096 ways to the bottom
pkg layer0a 1.0.0 ""; printf 'fn f*() -> Int:\n    1\n' > layer0a.stn; publish
i=1
while [ $i -le 12 ]; do
    p=$((i - 1))
    if [ $p = 0 ]; then below='layer0a = "1.0"'; else below="layer${p}a = \"1.0\"
layer${p}b = \"1.0\""; fi
    for x in a b; do
        pkg "layer$i$x" 1.0.0 "$below"; printf 'fn f*() -> Int:\n    1\n' > "layer$i$x.stn"; publish
    done
    i=$((i + 1))
done
mkdir "$tmp/layers" && cd "$tmp/layers" || exit 1
printf '[package]\nname = "layers"\nversion = "0.1.0"\n\n[dependencies]\nlayer12a = "1.0"\nlayer12b = "1.0"\n' > starnite.toml
s tree --why layer0a; expect "tree --why gives one line for each package that requires it" 0 "layer1a 1.0.0 -> layer0a 1.0.0" "layer1b 1.0.0 -> layer0a 1.0.0"
if [ "$(grep -vc '^note:' "$tmp/out")" = 2 ]; then ok; else bad "and no more"; fi

# ---------- a program with no manifest is built as it always was ----------
mkdir "$tmp/plainprog" && cd "$tmp/plainprog" || exit 1
printf 'fn main() ! io:\n    print("no manifest")\n' > hello.stn
s run hello.stn; expect "run without a manifest" 0 "no manifest"
run ls; refuse "and nothing is written next to it" "starnite.lock"

echo "$pass passed, $fail failed"
[ "$fail" = 0 ]
