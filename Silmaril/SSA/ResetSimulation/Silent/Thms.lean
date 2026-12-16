module

public import Silmaril.SSA.ResetSimulation.Cut.Thms

import Silmaril.Proofs.SSA.ResetSimulation.Silent

/-! Example of M9 in Neel Krishnaswami's calculus without a
decreasing variant. The original body jumps straight back. -/

public section

namespace SSA.ResetSimulation

open Ref BaseStructure ResourceLaws Nom Silmaril.SSA.FixIgnores SSA.Std RuleCorrespondence

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {k l : sig.LTy}
  {A : sig.Ty} {L : LTyR (model N) Γ l} {K : LTyR (model N) Γ k}
  {s : RTm (model N) Γ l (.lab k)}

/-- The original round has a recursive exit on every input. -/
theorem silent_bottom (s : RTm (model N) Γ l (.lab k)) (γ : (model N).env Γ) (x : (model N).ty A) :
    (RTm.fix (M := .arr A) s (.snd .stoup)).den γ x = ⊥ :=
  Proofs.silent_bottom s γ x

/-- Derive the loop equation for a silent back edge. This body
has no entry reset and admits no decreasing variant on live inputs. -/
theorem silent_cell (a : Tm sig .pure (A :: Γ) (.base .loc)) (P : Assn (model N) (A :: Γ))
    (hA : ∀ x : (model N).ty A, supp (𝔸 := N) x = ∅)
    (hs : Der (baseSpecs N) (HeapTypicality.effects N) (.lab .part L s K)) :
    Der (baseSpecs N) (HeapTypicality.effects N)
      (.eqLab L (.fix s (.snd .stoup)) (hv (ptAny a) (.fix s (.snd .stoup))) (inv P (ptAny a))) :=
  Proofs.silent_cell a P hA hs

end SSA.ResetSimulation
