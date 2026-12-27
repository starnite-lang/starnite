#!/bin/sh
# SPDX-License-Identifier: GPL-3.0-or-later
# starnite lsp (section 19.5): each script of tests/lsp/cases is a session with the language
# server about the programs of tests/lsp/project, and what the server answers is the reviewed
# copy next to the script. tests/lsp/client.ml is the client.
#   UPDATE=1 tests/lsp.sh    writes the answers as the new copies, to be read before they are kept
here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
starnite=${STARNITE:-"$root/_build/default/compiler/main.exe"}
client=${LSP_CLIENT:-"$root/_build/default/tests/lsp/client.exe"}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
fail=0; pass=0
cd "$here/lsp/project" || exit 1
for script in "$here"/lsp/cases/*.script; do
    name=$(basename "$script" .script)
    "$client" "$starnite" "$script" > "$tmp/out" 2> "$tmp/err"; st=$?
    if [ "${UPDATE:-}" = 1 ]; then cp "$tmp/out" "$here/lsp/cases/$name.expected"; fi
    if [ $st != 0 ]; then echo "FAIL lsp/$name: the client exited with status $st"; head -5 "$tmp/err"; fail=$((fail + 1))
    elif ! cmp -s "$tmp/out" "$here/lsp/cases/$name.expected"; then
        echo "FAIL lsp/$name: differs from $name.expected"; diff "$here/lsp/cases/$name.expected" "$tmp/out" | head -10; fail=$((fail + 1))
    # the server says nothing on its standard error unless it was sent what is not a message
    elif [ "$name" != robust ] && [ -s "$tmp/err" ]; then echo "FAIL lsp/$name: the server wrote to its standard error"; head -5 "$tmp/err"; fail=$((fail + 1))
    else pass=$((pass + 1)); fi
done

# the server ends when its input does, with a status that says it was not asked to
printf '' | "$starnite" lsp > "$tmp/out" 2>&1; st=$?
if [ $st = 1 ] && [ ! -s "$tmp/out" ]; then pass=$((pass + 1)); else echo "FAIL lsp/eof: status $st"; fail=$((fail + 1)); fi
# a header that claims more than the server takes
printf 'Content-Length: 99999999999\r\n\r\n{}' | "$starnite" lsp > "$tmp/out" 2> "$tmp/err"; st=$?
if [ $st = 1 ] && grep -q 'Content-Length' "$tmp/err"; then pass=$((pass + 1)); else echo "FAIL lsp/oversized: status $st"; fail=$((fail + 1)); fi

echo "lsp: $pass passed, $fail failed"
[ $fail = 0 ]
