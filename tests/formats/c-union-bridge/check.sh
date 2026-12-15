#!/usr/bin/env bash
set -euo pipefail
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
lake build --wfail +Silmaril.Prelude.CUnion.Bridge.Examples
lake env lean -DwarningAsError=true --run tests/formats/c-union-bridge/Compare.lean > "$dir/probe.c"
test "$(grep -c '^  if' "$dir/probe.c")" -eq 15
for cc in gcc "$(lean --print-prefix)/bin/clang"; do
  "$cc" -m64 -std=c11 -Wall -Werror -pedantic "$dir/probe.c" -o "$dir/probe"
  "$dir/probe"
done
echo "GCC and Clang agree on all 15 marked bytes across three samples"
