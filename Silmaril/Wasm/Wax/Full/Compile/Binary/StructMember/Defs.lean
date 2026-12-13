module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Binary.StructMember

/-- The GC prefix and subopcode, then the absolute type index and owner-local field index. -/
def octets (op : UInt8) (owner field : Nat) : List UInt8 :=
  [0xfb, op] ++ uleb owner ++ uleb field

def getOpcode : Option Target.Signage → UInt8
  | none => 0x02
  | some .signed => 0x03
  | some .unsigned => 0x04

/-- Exact instruction and singleton expression encodings. The cursor laws
require an empty hint table and preserve any trailing bytes. The reader
computes its own budget from the remaining input. -/
structure Readback (a : Target.BInstr) (bs : List UInt8) : Prop where
  emits : Decode.Emits (Binary.instr a) bs
  reads : Decode.ReadsN (do Decode.instr (← Decode.fuel)) bs a
  emitsExpr : Decode.Emits (Binary.expr [a]) (bs ++ [0x0b])
  readsExpr : Decode.ReadsN Decode.expr (bs ++ [0x0b]) [a]
  exprOf : Decode.exprOf ⟨(bs ++ [0x0b]).toArray⟩ = .ok [a]

end Silmaril.Wasm.Wax.Full.Binary.StructMember
