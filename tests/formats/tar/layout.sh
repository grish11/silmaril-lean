#!/usr/bin/env bash
set -euo pipefail
src=${1:?path to GNU tar 1.35 src/tar.h}
echo "3b726348044f4abd16efdc6fc492160fbfe1a263d1add46edb4fd52c2f767037  $src" | sha256sum -c -
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
sed '/^enum archive_format$/,/^union block$/ { /^union block$/!d; }' "$src" > "$dir/tar.h"
clang="$(lean --print-prefix)/bin/clang"
for target in 64 32 win; do
  c="$dir/$target.c"
  lake env lean -DwarningAsError=true --run tests/formats/tar/Compare.lean "$target" > "$c"
  test "$(grep -c '^_Static_assert' "$c")" -eq 172
  opts=(-std=c11 -Werror -fsyntax-only -include "$dir/tar.h" "$c")
  if [[ $target == win ]]; then
    "$clang" --target=x86_64-w64-windows-gnu "${opts[@]}"
  else
    gcc -m"$target" "${opts[@]}"
    "$clang" -m"$target" "${opts[@]}"
  fi
done
echo "172 checks passed on each of five compiler/target combinations"
