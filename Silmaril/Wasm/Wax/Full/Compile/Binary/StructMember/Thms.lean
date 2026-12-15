module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.StructMember.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.StructMember.Wire

/-! The extended writer and reader preserve the opcode and both numeric slots.
These laws need no typing context. Field existence, packing, mutability and
stack typing belong to validation. A reader may also accept padded LEBs, so
the laws do not assert byte identity for arbitrary input. -/

public section

namespace Silmaril.Wasm.Wax.Full.Binary.StructMember

/-- Ordinary, signed and unsigned reads use subopcodes 2, 3 and 4. -/
theorem get (s : Option Target.Signage) (i j : Nat) (hi : i < 2 ^ 32) (hj : j < 2 ^ 32) :
    Readback (.structGet s i j) (octets (getOpcode s) i j) :=
  Proofs.Wasm.Wax.Full.Binary.StructMember.get s i j hi hj

/-- A write uses subopcode 5, with the owner before the field. -/
theorem set (i j : Nat) (hi : i < 2 ^ 32) (hj : j < 2 ^ 32) :
    Readback (.structSet i j) (octets 0x05 i j) :=
  Proofs.Wasm.Wax.Full.Binary.StructMember.set i j hi hj

/-- Equal writer bytes force the same instruction, even for equivalent owners. -/
theorem Readback.injective {a b : Target.BInstr} {xs ys : List UInt8}
    (ha : Readback a xs) (hb : Readback b ys) (h : xs = ys) : a = b := by
  subst ys
  simpa using ha.exprOf.symm.trans hb.exprOf

end Silmaril.Wasm.Wax.Full.Binary.StructMember
