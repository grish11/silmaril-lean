module

import Silmaril.Machine.MachineIR.Defs
meta import Silmaril.Machine.MachineIR.Defs

/-! Executable census driver. Each input line gives the length assigned
by the disassembler followed by up to 15 bytes of executable memory. -/

open Silmaril.Machine.MachineIR

def classify : Op → String
  | .bir _ => "bir"
  | .prim (.int _) _ => "integer"
  | .prim (.simd _) _ => "simd"
  | .prim (.scalar _) _ => "scalar"
  | .prim (.sse2 _) _ => "sse2"
  | .prim (.packed _) _ => "packed"
  | .prim (.relative _) _ => "relative"
  | .prim (.baseInt _) _ => "baseInt"
  | .prim (.small _) _ => "small"
  | .prim (.stringOp _) _ => "string"

public def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let bytes ← (line.trimAscii.toString.splitOn " ").mapM fun field => do
      let some n := field.toNat? | throw (IO.userError "invalid byte")
      if n ≥ 256 then throw (IO.userError "byte out of range")
      pure (BitVec.ofNat 8 n)
    let size :: window := bytes | throw (IO.userError "missing length")
    let n := size.toNat
    if n == 0 || n > window.length || window.length > 15 then
      throw (IO.userError "invalid window")
    let bs := window.take n
    match compile bs with
    | none => output.putStrLn "unsupported"
    | some op =>
      if !validate bs op then throw (IO.userError "candidate failed validation")
      if decode window ≠ (decodeExact bs).map (·, n) then
        throw (IO.userError s!"window disagrees with slice {repr bs}")
      output.putStrLn (classify op)
