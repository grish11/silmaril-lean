#!/bin/sh
# Run from the repository root with WABT, Node and the pinned Lake on PATH.
set -eu
demo=examples/wasm-demos/forth-vm
out=$(mktemp)
trap 'rm -f "$out"' EXIT
wat2wasm "$demo/forth.wat" -o "$out"
cmp "$out" "$demo/forth.wasm"
wasm-validate "$demo/forth.wasm"

lake build --wfail +Silmaril.Wasm.Execution.ForthVM.Bytes
lake env lean -DwarningAsError=true --stdin <<'LEAN'
module
meta import Silmaril.Wasm.Execution.ForthVM.Bytes

#eval (do
  let file ← IO.FS.readBinFile "examples/wasm-demos/forth-vm/forth.wasm"
  unless file == Silmaril.Wasm.Execution.ForthVM.bytes do
    throw (IO.userError "forth.wasm differs from the bytes checked by Lean")
  IO.println s!"WAT, binary and Lean agree on {file.size} bytes." : IO Unit)
LEAN

node "$demo/test.mjs"
