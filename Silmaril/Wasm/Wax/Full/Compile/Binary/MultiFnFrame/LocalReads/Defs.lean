module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Defs
public import Silmaril.Wasm.Binary.Core.Instructions

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Binary.MultiFnFrame.LocalReads

/-- Local indices refer to the current function. Each occurrence contributes one instruction. -/
def target (xs : List Wasm.LocalIdx) : List Target.BInstr := xs.map fun i => .localGet i.toNat
def core (xs : List Wasm.LocalIdx) : List Wasm.Instr := xs.map Wasm.Instr.localGet

def chunk (i : Wasm.LocalIdx) : List UInt8 := 0x20 :: uleb i.toNat
def encoded (xs : List Wasm.LocalIdx) : List UInt8 := xs.flatMap chunk

/-- Count one opcode and the variable-width unsigned immediate per occurrence. -/
def size (xs : List Wasm.LocalIdx) : Nat := (xs.map fun i => 1 + (uleb i.toNat).length).sum

def tailBody (xs : List Wasm.LocalIdx) (j : Wasm.FuncIdx) : List Target.BInstr :=
  target xs ++ [.returnCall j.toNat]

def tailCore (xs : List Wasm.LocalIdx) (j : Wasm.FuncIdx) : Wasm.Expr :=
  core xs ++ [.returnCall j]

/-- The expression includes its final end byte. Code-entry size and locals precede it. -/
def tailBytes (xs : List Wasm.LocalIdx) (j : Wasm.FuncIdx) :=
  encoded xs ++ ((0x12 :: uleb j.toNat) ++ [0x0B])

end Silmaril.Wasm.Wax.Full.Binary.MultiFnFrame.LocalReads
