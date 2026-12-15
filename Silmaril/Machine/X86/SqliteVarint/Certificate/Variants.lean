module

public import Silmaril.Machine.X86.SqliteVarint.Certificate.Defs

/-! Hand-written candidate packets. These functions do not call the editor. -/

@[expose] public section

namespace Silmaril.X86.SqliteVarint.Certificate.Variants

open Silmaril.Machine.Ghidra Silmaril.Machine.Ghidra.Varint

/-- Loop back-edge, with a relocated live branch predicate. -/
def branch (k : Nat) : Varint.Instr :=
  let b := Varnode.u (0x12880 + 8 * (k+1)) 1
  ⟨23, 2, [.unary .BOOL_NEGATE b .ZF, .CBRANCH 16 b]⟩

/-- First store on the two-byte put path. Both temporaries are live.
INT_OR computes the byte in place of COPY. -/
def store (k : Nat) : Codec.Instr :=
  let a := Codec.Varnode.u (0x4780 + 8 * (k+1)) 8
  let b := Codec.Varnode.u (0x6a00 + 8 * (k+1)) 1
  ⟨226, 4, [.binary .INT_ADD a .RDI (.k 8 1), .binary .INT_OR b .SIL .SIL, .STORE_RAM a b]⟩

def length (k : Nat) := Varint.code.set 6 (branch k)
def codec (k : Nat) := Codec.code.set 57 (store k)

def lengthCert (k : Nat) : List Rule := (List.replicate Varint.code.length {}).set 6 ⟨k+1, false⟩
def codecCert (k : Nat) : List Rule := (List.replicate Codec.code.length {}).set 57 ⟨k+1, true⟩

end Silmaril.X86.SqliteVarint.Certificate.Variants
