#!/usr/bin/env bash
set -euo pipefail
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
lake build --wfail +Silmaril.Prelude.CUnion.Rep.Examples
lake env lean -DwarningAsError=true --run tests/formats/c-union-rep/Compare.lean > "$dir/probe.c"
test "$(grep -c '^    if' "$dir/probe.c")" -eq 5
for compiler in gcc "$(lean --print-prefix)/bin/clang"; do
  "$compiler" -m64 -std=c11 -Wall -Werror "$dir/probe.c" -o "$dir/probe"
  "$dir/probe"
done
echo "GCC and Clang agree on both active arms and their tags"
