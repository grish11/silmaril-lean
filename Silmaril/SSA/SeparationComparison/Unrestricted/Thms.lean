module

public import Silmaril.SSA.RAMovingFrame.Thms
public import Silmaril.SSA.SeparationComparison.Frames.Thms
import Silmaril.Proofs.SSA.SeparationComparison.Unrestricted.Temporary

/-! Two-way tests for Neel Krishnaswami's *ssa-v2*, concurrent (A3).
New Silmaril proofs on the original RA machine. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.SeparationComparison.Unrestricted
open Nom SepAlg Machine RA Silmaril.SSA.RAMovingFrame

variable {A V X : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X]
  {τ : A} {h : WStore A V} {U : View A} {z : X}

/-- Copying and immediately collecting a view agrees with returning the same
value even over unrestricted environments, if its names occur in the part. -/
theorem temporary_agree (key : h.val.val τ = some (.view U)) (hz : supp (𝔸 := A) z ⊆ supp h) :
    (raW A V).AgreeAlong (Tree.ret z) (temporary τ (Tree.ret z)) h :=
  Proofs.temporary_agree key hz

end SSA.SeparationComparison.Unrestricted
