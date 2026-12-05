module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Obligations.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.SubLaws

public section

/-! # Consequences of the stated obligations -/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- With `Task.typeDefsWf`, the run-time `checkWf` in `checkTypes` never rejects: the
type section check is exactly the definition check. -/
theorem checkTypes_eq_of_typeDefsWf (T : Task.typeDefsWf) (gs : List BRecType) :
    checkTypes gs = checkTypeDefs (gs.map eraseRec) := by
  unfold checkTypes
  cases h : checkTypeDefs (gs.map eraseRec) with
  | error e => rfl
  | ok u =>
    cases u
    have hw := (_root_.Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.TypeEnv.checkWf_iff).mpr
      (T gs h)
    simp [hw, bind, Except.bind, pure, Except.pure]

end Silmaril.Wasm.Wax.Full.Validate
