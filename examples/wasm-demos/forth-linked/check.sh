#!/bin/sh
# Run from the repository root with WABT, Node and the pinned Lake on PATH.
set -eu
demo=examples/wasm-demos/forth-linked
out=$(mktemp)
trap 'rm -f "$out"' EXIT
for name in forth inc double counter; do
  wat2wasm "$demo/$name.wat" -o "$out"
  cmp "$out" "$demo/$name.wasm"
  wasm-validate "$demo/$name.wasm"
done

# Read the three proved binaries from disk even if Lake's cache is warm.
lake build --wfail +Silmaril.Wasm.Execution.ForthLinked.Tests
lake env lean -DautoImplicit=false -DwarningAsError=true Silmaril/Wasm/Execution/ForthLinked/Tests.lean
node "$demo/test.mjs"
