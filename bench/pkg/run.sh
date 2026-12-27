#!/bin/sh
# SPDX-License-Identifier: GPL-3.0-or-later
# The package manager measured (section 3.8): time, memory and size on disk.
#
#   bench/pkg/run.sh            everything
#   PACKAGES=100 bench/pkg/run.sh   a smaller world for the end-to-end part (default 300)
#
# 1. the codecs (SHA-256, gzip, tar) next to sha256sum, gzip and tar
# 2. resolution against registries of three sizes, each run a process of its own
# 3. the commands on a registry of real packages: publish, fetch, a build with nothing to do,
#    verify, vendor, and what each leaves on disk, next to tar and sha256sum doing the same job
#
# Nothing leaves this machine: the registry, the cache and the packages are made under one
# temporary directory, which is removed at the end.
set -e
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
starnite=${STARNITE:-"$root/_build/default/compiler/main.exe"}
out=$(mktemp -d "${TMPDIR:-/tmp}/starnite-bench-pkg.XXXXXXXX")
trap 'rm -rf "$out"' EXIT
n=${PACKAGES:-300}
(cd "$root" && dune build ./bench/pkg/codec.exe ./bench/pkg/resolve.exe ./compiler/main.exe)
${CC:-cc} -O2 -o "$out/measure" "$here/measure.c"
m() { "$out/measure" "$@"; }
kib() { du -sk "$1" | cut -f1; }
bytes() { find "$1" -type f -print0 | xargs -0 cat | wc -c; }

echo "== codecs: 16 MiB inputs, MB/s of uncompressed data =="
"$root/_build/default/bench/pkg/codec.exe"

echo
echo "== resolution =="
resolve="$root/_build/default/bench/pkg/resolve.exe"
for size in "typical 300 30 10" "large 2000 50 40" "stress 20000 20 40"; do
    set -- $size
    echo "-- $1: $2 packages, $3 versions each, $4 named by the application"
    "$resolve" make "$out/reg-$1" "$2" "$3"
    m "one resolution, lock written and read" "$resolve" run "$out/reg-$1" "$2" "$4"
    rm -rf "$out/reg-$1"
done

echo
echo "== commands: $n packages, each depending on two others =="
export STARNITE_CACHE="$out/cache" STARNITE_REGISTRY="$out/reg" STARNITE_CONFIG="$out/none.toml" SOURCE_DATE_EPOCH=1798329600
"$starnite" registry init "$out/reg" > /dev/null
# package i depends on 2i+1 and 2i+2: a tree, so the application, which names the first, reaches
# them all. A name spells its number two letters to a digit, so that no two names are one edit
# apart, which a registry would hold back for review as a look-alike (section 3.8.5).
nm() { printf 'p%s' "$(printf '%d' "$1" | sed 's/0/bn/g; s/1/cp/g; s/2/dq/g; s/3/fr/g; s/4/gs/g; s/5/ht/g; s/6/jv/g; s/7/kw/g; s/8/lx/g; s/9/mz/g')"; }
i=$((n - 1))
while [ "$i" -ge 0 ]; do
    me=$(nm "$i"); d="$out/src/$me"; mkdir -p "$d"
    a=$((2 * i + 1)); b=$((2 * i + 2)); an=$(nm "$a"); bn=$(nm "$b")
    {
        printf '[package]\nname = "%s"\nversion = "1.0.0"\nlicense = "MIT"\ndescription = "package %d of the benchmark"\n\n[dependencies]\n' "$me" "$i"
        [ "$a" -lt "$n" ] && printf '%s = "1.0"\n' "$an"
        [ "$b" -lt "$n" ] && printf '%s = "1.0"\n' "$bn"
    } > "$d/starnite.toml"
    {
        [ "$a" -lt "$n" ] && printf 'import %s\n' "$an"
        [ "$b" -lt "$n" ] && printf 'import %s\n' "$bn"
        printf 'import %s.shapes\n\n## The number of packages at and under this one.\nfn count*() -> Int:\n    1' "$me"
        [ "$a" -lt "$n" ] && printf ' + %s.count()' "$an"
        [ "$b" -lt "$n" ] && printf ' + %s.count()' "$bn"
        printf '\n\nfn total_area*() -> Int:\n    var sum = 0\n    for s in shapes.sample():\n        sum += shapes.area(s)\n    sum\n\ntest "count":\n    assert count() >= 1\n\ntest "area":\n    assert total_area() == 3 * 2 * 2 + 5 * 5 + 2 * 7\n'
    } > "$d/$me.stn"
    cat > "$d/shapes.stn" <<'STN'
## Shapes with whole-number sizes, and what each covers.
type Shape* = Circle(Int) | Square(Int) | Rect(Int, Int)

## The area of a shape, with 3 for pi.
fn area*(s: Shape) -> Int:
    match s:
        Circle(r) -> 3 * r * r
        Square(a) -> a * a
        Rect(w, h) -> w * h

fn perimeter*(s: Shape) -> Int:
    match s:
        Circle(r) -> 2 * 3 * r
        Square(a) -> 4 * a
        Rect(w, h) -> 2 * (w + h)

fn sample*() -> Array[Shape]:
    [Circle(2), Square(5), Rect(2, 7)]

fn describe*(s: Shape) -> Str:
    match s:
        Circle(r) -> f"a circle of radius {r}"
        Square(a) -> f"a square of side {a}"
        Rect(w, h) -> f"a rectangle {w} by {h}"

fn largest*(shapes: Array[Shape]) -> Int:
    var best = 0
    for s in shapes:
        if area(s) > best:
            best = area(s)
    best
STN
    printf '# %s\n\nPackage %d of the package manager benchmark.\n' "$me" "$i" > "$d/README.md"
    i=$((i - 1))
done
start=$(date +%s.%N)
i=$((n - 1))
while [ "$i" -ge 0 ]; do
    (cd "$out/src/$(nm "$i")" && "$starnite" publish --as bench > /dev/null) || { echo "publish of package $i failed"; exit 1; }
    i=$((i - 1))
done
end=$(date +%s.%N)
echo "publish: $(echo "($end - $start) * 1000 / $n" | bc -l | cut -d. -f1) ms a package (checked, tested and reviewed by the registry each time)"

mkdir "$out/app" && cd "$out/app"
first=$(nm 0)
printf '[package]\nname = "app"\nversion = "0.1.0"\n\n[dependencies]\n%s = "1.0"\n' "$first" > starnite.toml
printf 'import %s\n\nfn main() ! io:\n    print(f"{%s.count()} packages")\n' "$first" "$first" > main.stn
m "resolve and write the lock ($n packages)" "$starnite" tree > /dev/null
# publishing built each package against its dependencies, which put them in the cache
rm -rf "$out/cache"
m "fetch into an empty cache" "$starnite" fetch
m "fetch again (nothing to do)" "$starnite" fetch
m "tree (reads the lock)" "$starnite" tree > /dev/null
m "deps" "$starnite" deps > /dev/null
m "verify (every tree hashed again)" "$starnite" verify --quiet
m "check, all $n packages imported" "$starnite" check main.stn
"$starnite" run --interp main.stn
# what the package manager adds to a build that uses none of its packages
printf 'fn main() ! io:\n    print("hello")\n' > hello.stn
mkdir "$out/plain" && cp hello.stn "$out/plain/hello.stn"
m "check hello.stn, $n packages locked" "$starnite" check hello.stn
m "check hello.stn, no manifest" "$starnite" check "$out/plain/hello.stn"
m "check hello.stn, --locked --offline" "$starnite" check --locked --offline hello.stn
m "vendor" "$starnite" vendor
rm -rf vendor
m "update (nothing newer)" "$starnite" update

echo
echo "-- the same job with tar, gzip and sha256sum: unpack and hash $n archives"
mkdir "$out/sys"
cat > "$out/sys.sh" <<'SH'
for f in "$1"/pkg/*/*.tar.gz; do
    d="$2/$(basename "$f" .tar.gz)"; mkdir -p "$d"
    gzip -dc "$f" | tee "$2/x.tar" | sha256sum > /dev/null
    tar -xf "$2/x.tar" -C "$d"
done
SH
m "tar + gzip + sha256sum" sh "$out/sys.sh" "$out/reg" "$out/sys"
rm -f "$out/sys/x.tar"

echo
echo "-- on disk"
src=$(bytes "$out/src"); arch=$(find "$out/reg/pkg" -name '*.tar.gz' -print0 | xargs -0 cat | wc -c)
echo "source of the $n packages:        $((src / 1024)) KiB in $(find "$out/src" -type f | wc -l) files"
echo "archives in the registry:          $((arch / 1024)) KiB ($((arch * 100 / src))% of the source); gzip -9 of the same tars: $(for f in "$out"/reg/pkg/*/*.tar.gz; do gzip -dc "$f" | gzip -9 | wc -c; done | awk '{ s += $1 } END { print int(s / 1024) }') KiB"
echo "index, summaries and log:          $(( ($(bytes "$out/reg") - arch) / 1024 )) KiB ($(bytes "$out/reg/index") bytes of index, $(wc -c < "$out/reg/log") of log)"
echo "the registry as files take:        $(kib "$out/reg") KiB of disk blocks"
echo "the cache (each tree once):        $(( $(bytes "$out/cache") / 1024 )) KiB of files, $(kib "$out/cache") KiB of disk blocks"
echo "what tar unpacked:                 $(kib "$out/sys") KiB of disk blocks"
echo "starnite.lock:                     $(wc -c < starnite.lock) bytes, $(( $(wc -c < starnite.lock) / n )) a package"
