module

public import Silmaril.SSA.BasePreservation.Generation.Thms
public import Silmaril.SSA.BaseStructure.Weakening.Thms

/-!
# Observations with an imprecise footprint

New results on Neel Krishnaswami's *ssa-v2*, base S2 and S7.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.BasePreservation.Coarse

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard Escape SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty}

/-- The written resource premise of the observation equation. -/
noncomputable def enabled (Q : Assn (model N) (A :: Γ)) (v : Tm sig .pure Γ A) :
    Assn (model N) Γ := (Q.subst v).star .top

end SSA.BasePreservation.Coarse
