module

public import Silmaril.SSA.Krishnaswami.Trans.Equivalence.Thms

import Silmaril.Proofs.SSA.CalculiTranslations.Loop

/-! # Exit and feedback as two labels
New proofs for Neel Krishnaswami’s *ssa-v2* sequential calculi. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.CalculiTranslations

variable {S : Sig} {ε : Eff} {Γ : Ctx S} {A : S.Ty}

variable {B : S.Ty}

/-- The exit-first fix decodes to iteration, up to let-η. -/
theorem decode_loop (start : Tm S .pure Γ A)
    (body : Reg S (A :: Γ) (.prod (.arr B) (.arr A))) :
    Eqv (LTm.D (.app (.fix .stoup (.lam body)) start)) (.iter start.up body.D) :=
  Proofs.decode_loop start body

/-- CPS of the tagged loop equals the two-label implementation. -/
theorem label_loop (start : Tm S .pure Γ A)
    (body : Reg S (A :: Γ) (.prod (.arr B) (.arr A))) :
    LEqv ((Tm.iter start.up body.D).C (.app (.stoup (L := .arr B)) (.var .z)))
      (.app (.fix .stoup (.lam body)) start) :=
  Proofs.label_loop start body

end SSA.CalculiTranslations
