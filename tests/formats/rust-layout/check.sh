#!/usr/bin/env bash
# Run from the repository root with the three Rust target libraries installed.
set -euo pipefail
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
lake build --wfail Silmaril.Prelude.RustLayout.Defs
lake env lean -DwarningAsError=true --run tests/formats/rust-layout/Compare.lean "$dir"
for src in "$dir"/*.rs; do
  target=$(basename "$src" .rs)
  rustc -Dwarnings --crate-name layouts --target "$target" --crate-type lib \
    --emit metadata "$src" -o "$dir/check.rmeta"
  clang -Werror -std=c11 -target "$target" -fsyntax-only "$dir/$target.c"
  echo "$target passed $(grep -c 'assert!' "$src") Rust and $(wc -l < "$dir/$target.c") C checks"
done
