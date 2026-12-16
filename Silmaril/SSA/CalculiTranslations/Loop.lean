module

public import Silmaril.SSA.CalculiTranslations.Defs
public import Silmaril.SSA.Krishnaswami.Trans.Equivalence.Thms
public import Silmaril.SSA.Krishnaswami.Lab.Sound.Thms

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

/-- The two jumps decode literally to the exit and feedback tags. -/
theorem factorial_body : Factorial.jumps.D = Factorial.tagged.up :=
  Proofs.factorial_body

/-- The example of §3.2 is an equation of the label calculus, for uninterpreted arithmetic symbols. -/
theorem factorial_cps :
    LEqv (Factorial.direct.C (.app (.stoup (L := .arr Factorial.number)) (.var .z))) Factorial.labels :=
  Proofs.factorial_cps

open CategoryTheory
universe u v w

/-- Both presentations of the example agree in every indexed Elgot Freyd interpretation. -/
theorem factorial_denotation {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V]
    [Distributive V] {K : IndexedElgotFreyd.{w} V} (I : Interp Factorial.signature K) :
    I.interpL Factorial.labels = I.interp Factorial.direct :=
  (I.sound_lab factorial_cps.symm).trans (I.interpL_C_dispatch (.arr Factorial.number) Factorial.direct)

end SSA.CalculiTranslations
