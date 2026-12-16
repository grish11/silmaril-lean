module

public import Silmaril.SSA.AddressSimulation.Transport.Thms

import Silmaril.Proofs.SSA.AddressSimulation.Silent

/-! Example of M9 in Neel Krishnaswami's calculus without a
decreasing variant. The original body jumps straight back. -/

public section

namespace SSA.AddressSimulation

open ResetSimulation Ref BaseStructure ResourceLaws Nom Silmaril.SSA.FixIgnores SSA.Std RuleCorrespondence

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {k l : sig.LTy}
  {A : sig.Ty} {L : LTyR (model N) Γ l} {K : LTyR (model N) Γ k}
  {s : RTm (model N) Γ l (.lab k)}

/-- The original round has a recursive exit on every input. -/
theorem silent_bottom (s : RTm (model N) Γ l (.lab k)) (γ : (model N).env Γ) (x : (model N).ty A) :
    (RTm.fix (M := .arr A) s (.snd .stoup)).den γ x = ⊥ :=
  Proofs.silent_bottom s γ x

/-- Idempotence supplies the round equation, even when the argument is
a location. The square is entirely syntactic. -/
theorem silent_square (a : Tm sig .pure (A :: Γ) (.base .loc)) (P : Assn (model N) (A :: Γ))
    (K : LTyR (model N) Γ k) :
    Der (baseSpecs N) (HeapTypicality.effects N) (.eqLab (.prod K (inv P (ptAny a)))
      (onBack (ptAny a) (.snd .stoup)) (hv (ptAny a) (onBack (ptAny a) (.snd .stoup))) (inv P (ptAny a))) :=
  Proofs.silent_square a P K

/-- The address can also be passed as the loop argument. -/
theorem silent_address (a : Tm sig .pure (A :: Γ) (.base .loc)) (P : Assn (model N) (A :: Γ))
    (hs : On (baseSpecs N) (HeapTypicality.effects N) WithoutReplaceInv (.lab .part L s K)) :
    Der (baseSpecs N) (HeapTypicality.effects N)
      (.eqLab L (.fix s (.snd .stoup)) (hv (ptAny a) (.fix s (.snd .stoup))) (inv P (ptAny a))) :=
  Proofs.silent_address a P hs

end SSA.AddressSimulation
