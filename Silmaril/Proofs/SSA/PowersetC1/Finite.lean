module

public import Silmaril.SSA.PowersetC1.Rules

/-! Specialization of a single derivation, including value binders,
ghost elimination, the loop invariant and the simulation square. -/

public section

namespace Silmaril.SSA.PowersetC1.Proofs

open _root_.SSA SSA.SepAlg AssertionPowerset PowersetC1.Finite

universe u
variable {H : Type} [SepAlg H] {S : Sig} {C : Spec H S}
  {I : Type u} {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {t s : LTm S Γ L P}
  {U : Pred C I Γ P} {Q : Pred C I Γ (.lab L)}

private theorem dropStep {A : S.Ty} (γ : C.Env Γ) (y : C.impl.ty A) (x : C.Arg P) :
    Spec.Step (C := C) ⟨t.wk (B := A), (γ, y), x⟩ ⟨t, γ, x⟩ := by
  have h := Spec.Step.ren (C := C) (γ := (γ, y)) (x := x) (Ren.wk (A := A)) t
  rw [Interp.ren_wk] at h
  exact h

theorem specialize_typing (h : Typing C t U Q) : ∀ i, C.Typed t (U i) (Q i) := by
  intro i γ x
  induction h with
  | stoup => exact .stoup
  | top => exact x.elim
  | fst _ ih => exact .fst (ih i γ (.inl x))
  | snd _ ih => exact .snd (ih i γ (.inr x))
  | pair _ _ ht hs =>
    cases x with
    | inl y => exact .left (ht i γ y)
    | inr y => exact .right (hs i γ y)
  | lam _ ih => exact .lam (ih i (γ, x) .unit)
  | app v _ ih => exact .app (ih i γ (C.interp.interpP v γ))
  | let_ v _ ih =>
    exact .let_ (.conseq (ih i (γ, C.interp.interpP v γ) .unit) (fun _ h => ⟨h, rfl⟩) le_rfl)
  | letpair v _ ih =>
    let y := C.interp.interpP v γ
    exact .letpair (.conseq (ih i ((γ, y.1), y.2) .unit) (fun _ h => ⟨h, rfl⟩) le_rfl)
  | case v _ _ ht hs =>
    cases e : C.interp.interpP v γ with
    | inl y => exact .caseL e (.conseq (ht i (γ, y) .unit) (fun _ h => ⟨h, e⟩) le_rfl)
    | inr y => exact .caseR e (.conseq (hs i (γ, y) .unit) (fun _ h => ⟨h, e⟩) le_rfl)
  | abort v => exact (C.interp.interpP v γ).elim
  | op a _ ih => exact .op (a.ghost i γ) (a.frame i γ) (fun y => ih i (γ, y) .unit)
  | slet _ _ hs ht => exact .slet _ (ht i γ x) (hs i γ)
  | fix _ _ hs ht => exact .fix _ _ (hs i γ) (ht i γ)
  | conseq _ a b ih => exact .conseq (ih i γ x) (a i γ x) (b i γ)
  | union _ _ ht hs =>
    apply Spec.der_iff.mpr
    exact Set.union_subset (Spec.der_need (ht i γ x)) (Spec.der_need (hs i γ x))
  | existsGhost _ ih =>
    exact Spec.der_iff.mpr (Set.iUnion_subset fun y => Spec.der_need (ih (i, y) γ x))
  | existsData _ ih =>
    apply Spec.der_iff.mpr
    refine Set.iUnion_subset fun y => ?_
    exact Spec.der_need ((Spec.step_der (dropStep γ y x) _ _).mp
      (Spec.remove_frame (ih i (γ, y) x)))
  | empty => exact .cover fun _ k => k.elim
  | frame F _ ih => exact .frame (F i γ) rfl (ih i γ x)

end Silmaril.SSA.PowersetC1.Proofs
