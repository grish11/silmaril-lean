module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.StructPair.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.StructPair

public section

namespace Silmaril.Wasm.Wax.Full.Validate.StructPair

open Binary.Decode.NumericGroups

/-- Both field targets must be below the end of the pair's recursion group.
Later numeric signatures do not enlarge this scope. Binary size limits are
separate obligations when writing the section. -/
theorem checkTypes_iff (pre post : List Signature) (i j : Nat) :
    checkTypes (types pre post i j) = .ok () ↔ i < pre.length + 2 ∧ j < pre.length + 2 :=
  Proofs.Wasm.Wax.Full.Compile.Validate.StructPair.checkTypes_iff pre post i j

/-- A types-only module has the same boundary with either custom-descriptor setting. -/
theorem checkModule_iff (pre post : List Signature) (i j : Nat) (cd : Bool) :
    checkModule { types := types pre post i j } cd = .ok ↔ i < pre.length + 2 ∧ j < pre.length + 2 :=
  Proofs.Wasm.Wax.Full.Compile.Validate.StructPair.checkModule_iff pre post i j cd

/-- The first struct refers forward to the second, which refers back to the first. -/
theorem mutual_ok (pre post : List Signature) (cd : Bool) :
    checkTypes (types pre post (pre.length + 1) pre.length) = .ok () ∧
      checkModule { types := types pre post (pre.length + 1) pre.length } cd = .ok := by
  rw [checkTypes_iff, checkModule_iff]
  omega

/-- A reference into a later group or beyond the table is invalid. The module
checker preserves the type checker's diagnostic. -/
theorem rejects (pre post : List Signature) (i j : Nat) (cd : Bool)
    (h : pre.length + 2 ≤ i ∨ pre.length + 2 ≤ j) :
    ∃ msg, checkTypes (types pre post i j) = .error msg ∧
      checkModule { types := types pre post i j } cd = .invalid msg :=
  Proofs.Wasm.Wax.Full.Compile.Validate.StructPair.rejects pre post i j cd h

end Silmaril.Wasm.Wax.Full.Validate.StructPair
