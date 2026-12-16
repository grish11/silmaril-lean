module

public import Silmaril.SSA.CalculiTranslations.Defs

import Silmaril.Proofs.SSA.CalculiTranslations.Sharing

/-! # Sharing the CPS continuation
New proofs for Neel Krishnaswami’s *ssa-v2* sequential calculi. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.CalculiTranslations

variable {S : Sig} {ε : Eff} {Γ : Ctx S} {A : S.Ty}

variable {L : S.LTy} {Δ : Ctx S}

/-- The actual translation factors through contexts that use the continuation at most once. -/
theorem Cren_affine (a : Tm S ε Γ A) (ρ : Ren Γ Δ) : Affine L (a.Cren ρ) :=
  Proofs.Cren_affine a ρ

/-- Such contexts never increase the number of incoming stoup references. -/
theorem Affine.uses_le {f : Reg S Γ L → Reg S Δ L} (hf : Affine L f) (r : Reg S Γ L) :
    uses (f r) ≤ uses r :=
  Proofs.Affine.uses_le hf r

end SSA.CalculiTranslations
