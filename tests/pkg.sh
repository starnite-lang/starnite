#!/bin/sh
# SPDX-License-Identifier: GPL-3.0-or-later
# Packages (section 3.8): the package commands and the checks of a build with dependencies, on a
# registry made in a temporary directory. Nothing leaves this machine: the registry, the cache
# and the git repository the tests use are all under one directory that is removed at the end.
here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
starnite=${STARNITE:-"$root/_build/default/compiler/main.exe"}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/starnite-pkg.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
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
else
    echo "git is not installed: the git dependency tests were skipped"
fi

# ---------- a registry package that can do more after a breaking version ----------
pkg json 3.0.0 'util = "1.1"'
cp "$tmp/src/json-2.1.0/"*.stn .
sed -i 's/fn parse\*(s: Str) -> Int:/fn parse*(s: Str) -> Int ! io:\n    print("parsing")/' json.stn
printf '\ntest "parse":\n    assert parse("ab") == 4\n' >> json.stn
publish; expect "publish json 3.0.0, which performs io" 0 "published 3.0.0"
run cat "$tmp/reg/pkg/json/json-3.0.0.caps"; expect "the registry keeps its capability summary" 0 "fn	json.parse	io"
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

echo "$pass passed, $fail failed"
[ "$fail" = 0 ]
