module

public import Silmaril.SSA.SequentialFoundations.Separation.Defs

/-! # Signature restrictions in Neel Krishnaswami's two separation results -/

@[expose] public section

namespace SSA.SequentialFoundations.Proofs

variable {S : Sig}

/-- Krishnaswami's separation argument works for any relational interpretation. -/
theorem separated (I : Interp S TypeModel.rel.{0}) :
    ¬ Eqv (Tm.inl .unit : Tm S .imp [] (.sum .unit .unit)) (.inr .unit) := by
  intro h
  have eq := congrFun (I.sound h) PUnit.unit
  have hl : (Sum.inl PUnit.unit : PUnit ⊕ PUnit) ∈
      I.interp (Tm.inl .unit : Tm S .imp [] (.sum .unit .unit)) PUnit.unit :=
    ⟨PUnit.unit, rfl, rfl⟩
  rw [eq] at hl
  obtain ⟨_, _, hr⟩ := hl
  cases hr

theorem collapse_iter {Γ : Ctx S} {A : S.Ty} (v : Tm S .pure Γ .zero) (a b : Tm S .imp Γ A) :
    Eqv a b := by
  have h := (Eqv.zero_eta_pure v a.wk).symm.trans (Eqv.zero_eta_pure v b.wk)
  simpa only [Tm.subst₁_wk] using h

theorem collapse_lab {Γ : Ctx S} {L : S.LTy} {P : S.CTy} (v : Tm S .pure Γ .zero)
    (a b : LTm S Γ L P) : LEqv a b := by
  apply LEqv.iff_D.mpr
  cases P with
  | reg => exact collapse_iter v _ _
  | lab _ => exact collapse_iter v.wk _ _

theorem collapse_value {U : EEC.Side S} {Γ : EEC.Ctx S} {A : EEC.VTy S.Base}
    (v : EEC.Val S Γ .zero) (a b : EEC.Val S Γ A) : EEC.VEq U a b := by
  have h := (EEC.VEq.zero_eta (U := U) v a.wk).symm.trans (EEC.VEq.zero_eta v b.wk)
  simpa only [EEC.Val.wk_subst₁] using h

theorem collapse_computation {U : EEC.Side S} {Γ : EEC.Ctx S} {Δ : EEC.Stoup S} {P : EEC.CTy S.Base}
    (v : EEC.Val S Γ .zero) (a b : EEC.Cmp S Γ Δ P) : EEC.CEq U a b := by
  have h := (EEC.CEq.zero_eta (U := U) v a.wk).symm.trans (EEC.CEq.zero_eta v b.wk)
  simpa only [EEC.Cmp.wk_subst₁] using h

end SSA.SequentialFoundations.Proofs
