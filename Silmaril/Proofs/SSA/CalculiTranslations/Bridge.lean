module

public import Silmaril.SSA.Krishnaswami.Trans.CPS.Thms
public import Silmaril.SSA.Krishnaswami.Trans.LabTheory.Thms
public import Silmaril.SSA.Krishnaswami.EEC.DualInvol.Thms
public import Silmaril.SSA.Krishnaswami.Trans.CEqv.Thms

public section

namespace SSA.CalculiTranslations.Proofs

variable {S : Sig} {ε : Eff} {Γ : Ctx S} {A : S.Ty}

open EEC (CEq Side)

private theorem cast_iff {Γ Δ : EEC.Ctx S} {L M : EEC.Stoup S} {P : EEC.CTy S.Base}
    (g : Γ = Δ) (l : L = M) (x y : EEC.Cmp S Γ L P) :
    CEq Side.pure (x.cast g l rfl) (y.cast g l rfl) ↔ CEq Side.pure x y := by
  subst Δ
  subst M
  rfl

theorem identity_cps (U : Side S) (a : Tm S ε Γ A) :
    CEq U (a.C (.app (.stoup (L := .arr A)) (.var .z))).toCmp a.Ec := by
  let r : Reg S (A :: Γ) (.arr A) := .app .stoup (.var .z)
  have he : CEq U (.lam r.toCmp) (.stoup : EEC.Cmp S (EEC.ofCtx Γ) _ (.arr (EEC.ofTy A) .ans)) := by
    exact CEq.arr_eta .stoup
  have h := (a.C_toCmp U r).trans (CEq.ssubst_right a.Ec he)
  rwa [EEC.Cmp.ssubst_stoup] at h

theorem embedding_iff_cps {δ : Eff} (a : Tm S ε Γ A) (b : Tm S δ Γ A) :
    CEq Side.pure a.E b.E ↔ CEq Side.pure
      (a.C (.app (.stoup (L := .arr A)) (.var .z))).toCmp
      (b.C (.app (.stoup (L := .arr A)) (.var .z))).toCmp := by
  have h := cast_iff (EEC.dv_ofCtx Γ) (congrArg some (EEC.dc_F_ofTy A)) a.E.dc b.E.dc
  rw [Tm.E_dc_cast, Tm.E_dc_cast, CEq.dc_iff_pure] at h
  have x := identity_cps Side.pure a
  have y := identity_cps Side.pure b
  exact ⟨fun e => x.trans ((h.mpr e).trans y.symm), fun e => h.mp (x.symm.trans (e.trans y))⟩

theorem embedding_congr {a b : Tm S .imp Γ A} (eq : Eqv a b) : CEq Side.pure a.E b.E := by
  apply (embedding_iff_cps a b).mpr
  exact (Tm.C_eqv eq _).toCEq_pure

private theorem cast_app {Γ Δ : EEC.Ctx S} {A B : EEC.VTy S.Base}
    (g : Γ = Δ) (l : A = B) (v : EEC.Val S Γ A) :
    (EEC.Cmp.app (.stoup (P := .arr A .ans)) v).cast g
      (congrArg (fun X => some (EEC.CTy.arr X .ans)) l) rfl =
      .app .stoup (v.cast g l) := by
  subst Δ
  subst B
  rfl

theorem embedding_return (v : Tm S .pure Γ A) :
    CEq Side.pure v.E (.ret v.toVal) := by
  apply CEq.dc_iff_pure.mp
  apply (cast_iff (EEC.dv_ofCtx Γ) (congrArg some (EEC.dc_F_ofTy A)) _ _).mp
  rw [Tm.E_dc_cast]
  have h := (v.C_pure (.app (.stoup (L := .arr A)) (.var .z))).toCEq_pure
  refine (identity_cps _ v).symm.trans (h.trans ?_)
  simp only [LTm.subst₁, LTm.subst, Tm.subst, Subst.cons, Tm.up_pure, LTm.toCmp_app]
  simp only [EEC.Cmp.ret, EEC.Cmp.dc_tens, EEC.Cmp.dc_star, EEC.Cmp.stoup_ssubst]
  change CEq _ (.app .stoup v.toVal)
    ((EEC.Cmp.app (.stoup (P := .arr _ .ans)) v.toVal.dv).cast _ _ _)
  rw [cast_app (EEC.dv_ofCtx Γ) (EEC.dv_ofTy A), Tm.toVal_dv]
  exact .refl _

theorem double_dual_not_literal (S : Sig) (U : Side S) :
    ∃ t : EEC.Cmp S [] (some (.with_ .one .one)) .one,
      t.dc.dc ≠ t ∧ CEq U t.dc.dc t := by
  let t : EEC.Cmp S [] (some (.with_ .one .one)) .one := .fst (.let_ .unit .stoup)
  refine ⟨t, ?_, CEq.dc_dc_stoup U t⟩
  simp only [t, EEC.Cmp.dc_fst, EEC.Cmp.dc_let, EEC.Cmp.dc_stoup, EEC.Cmp.dc_inl,
    EEC.Cmp.ssubst, EEC.Cmp.wk, EEC.Cmp.ren, EEC.Val.dv]
  intro h
  cases h

end SSA.CalculiTranslations.Proofs
