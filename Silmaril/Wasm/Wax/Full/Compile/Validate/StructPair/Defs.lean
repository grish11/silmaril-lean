module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.NumericDefs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Validate.StructPair

open Binary.Decode.NumericGroups

/-- A final struct with one unnamed, immutable, nullable reference field. -/
def member (i : Nat) : Target.BSubType :=
  { typ := .struct #[(none, ⟨false, .value (.ref ⟨true, .type i⟩)⟩)],
    supertype := none, final := true }

/-- The two field targets are absolute type indices. -/
def group (i j : Nat) : Target.BRecType :=
  #[(none, member i), (none, member j)]

/-- The structs occupy indices `pre.length` and `pre.length + 1`. -/
def types (pre post : List Signature) (i j : Nat) : List Target.BRecType :=
  pre.map single ++ group i j :: post.map single

end Silmaril.Wasm.Wax.Full.Validate.StructPair
