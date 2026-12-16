module

public import Silmaril.SSA.CalculiTranslations.Defs
public import Silmaril.SSA.Krishnaswami.EEC.DualEqv.Thms

public section

namespace SSA.CalculiTranslations.Proofs

open EEC (CEq Side Cmp)
variable {S : Sig}

theorem separate_combine (U : Side S) (A B : EEC.VTy S.Base) (P : EEC.CTy S.Base) :
    CEq U ((separate A B P).ssubst (combine A B P)) .stoup := by
  refine CEq.trans ?_ (.with_eta .stoup)
  simp only [combine, separate, Cmp.ssubst, Cmp.wk, Cmp.ren, EEC.Val.ren, EEC.Ren.lift]
  apply CEq.pair_congr
  · refine CEq.trans ?_ (.arr_eta _)
    apply CEq.lam_congr
    exact (CEq.arr_beta _ _).trans (.case_beta_l _ _ _)
  · refine CEq.trans ?_ (.arr_eta _)
    apply CEq.lam_congr
    exact (CEq.arr_beta _ _).trans (.case_beta_r _ _ _)

theorem combine_separate (U : Side S) (A B : EEC.VTy S.Base) (P : EEC.CTy S.Base) :
    CEq U ((combine A B P).ssubst (separate A B P)) .stoup := by
  refine CEq.trans ?_ (.arr_eta .stoup)
  simp only [combine, separate, Cmp.ssubst, Cmp.wk, Cmp.ren, EEC.Val.ren, EEC.Ren.lift]
  apply CEq.lam_congr
  let e : Cmp S [.sum A B, .sum A B] (some (.arr (.sum A B) P)) P := .app .stoup (.var .z)
  refine CEq.trans ?_ (.case_eta (.var .z) e)
  refine CEq.case_congr (.refl _) ?_ ?_
  · exact (CEq.app_congr (.fst_pair _ _) (.refl _)).trans (.arr_beta _ _)
  · exact (CEq.app_congr (.snd_pair _ _) (.refl _)).trans (.arr_beta _ _)

private theorem inverse_dual {P Q : EEC.CTy S.Base} (U : Side S)
    (f : Cmp S [] (some P) Q) (g : Cmp S [] (some Q) P)
    (e : CEq Side.none (g.ssubst f) .stoup) :
    CEq U (f.dc.ssubst g.dc) .stoup := by
  have du : (Side.none : Side S).Dual U := ⟨fun _ h => h.elim, fun _ h => h.elim⟩
  exact (CEq.dc_ssubst U g f).symm.trans (e.dc du)

theorem tensor_sum (U : Side S) (A B : EEC.VTy S.Base) (P : EEC.CTy S.Base) :
    ∃ (f : Cmp S [] (some (.tensor (.sum A B) P)) (.oplus (.tensor A P) (.tensor B P)))
      (g : Cmp S [] (some (.oplus (.tensor A P) (.tensor B P))) (.tensor (.sum A B) P)),
      CEq U (g.ssubst f) .stoup ∧ CEq U (f.ssubst g) .stoup := by
  rw [← EEC.VTy.dv_dv A, ← EEC.VTy.dv_dv B, ← EEC.CTy.dc_dc P]
  let t := combine A.dv B.dv P.dc
  let u := separate A.dv B.dv P.dc
  exact ⟨t.dc, u.dc, inverse_dual U u t (combine_separate .none _ _ _),
    inverse_dual U t u (separate_combine .none _ _ _)⟩

end SSA.CalculiTranslations.Proofs
