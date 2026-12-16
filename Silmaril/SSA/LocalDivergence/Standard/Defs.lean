module

public import Silmaril.SSA.Krishnaswami.Std.EqPool.Thms
public import Silmaril.SSA.LocalDivergence.Critical.Thms

/-!
# Standard labels and the outcomes of ghost instructions

Neel Krishnaswami's *ssa-v2*, notes/concurrent/model.md §5.8.
See NOTICES/KrishnaswamiSSA. These tests are new.
-/

@[expose] public section
namespace SSA.LocalDivergence.Standard
open Nom Pool Ref SSA.Std

variable {A : Type} [DecidableEq A] [Infinite A]

/-- Only inhale is tested. Outcomes include the enlarged heap and are
quotiented by renaming bound names. -/
def FiniteInhale (w : Heap A) : (model A).sig.Act → Prop
  | ⟨.inr (.inhale _), f⟩ => (inhaleSet f w).Finite
  | _ => True

/-- A condition on individual instructions, including those inside a fork.
Structural pool operations need no additional test. -/
def Allowed : (thrSigF A (Fml A) (model A).sig).Act → Prop
  | ⟨.inl k, v⟩ => ∀ w, FiniteInhale w ⟨k, v⟩
  | _ => True

end SSA.LocalDivergence.Standard
