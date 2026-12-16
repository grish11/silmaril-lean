module

public import Silmaril.SSA.CalculiTranslations.Defs
public import Silmaril.SSA.Krishnaswami.Trans.Equivalence.Thms

public section

namespace SSA.CalculiTranslations.Proofs

variable {S : Sig} {ε : Eff} {Γ : Ctx S} {A : S.Ty}

variable {B : S.Ty}

theorem decode_loop (start : Tm S .pure Γ A)
    (body : Reg S (A :: Γ) (.prod (.arr B) (.arr A))) :
    Eqv (LTm.D (.app (.fix .stoup (.lam body)) start)) (.iter start.up body.D) := by
  simp only [LTm.D, Tm.subst₁, Tm.subst, Subst.cons, Tm.wk₁_subst_cons_lift,
    Subst.lift_id, Tm.subst_id, Subst.id, Tm.up]
  exact Eqv.let_eta _

theorem label_loop (start : Tm S .pure Γ A)
    (body : Reg S (A :: Γ) (.prod (.arr B) (.arr A))) :
    LEqv ((Tm.iter start.up body.D).C (.app (.stoup (L := .arr B)) (.var .z)))
      (.app (.fix .stoup (.lam body)) start) := by
  exact LEqv.iff_D_reg.mpr ((Eqv.D_C_app _).trans (decode_loop start body).symm)

theorem factorial_body : Factorial.jumps.D = Factorial.tagged.up := by
  simp only [Factorial.jumps, Factorial.tagged, LTm.D, Tm.subst₁, Tm.substTop, Tm.subst, Tm.up,
    Subst.cons]

theorem factorial_cps :
    LEqv (Factorial.direct.C (.app (.stoup (L := .arr Factorial.number)) (.var .z))) Factorial.labels := by
  rw [Factorial.direct, ← factorial_body]
  exact label_loop Factorial.start Factorial.jumps

end SSA.CalculiTranslations.Proofs
