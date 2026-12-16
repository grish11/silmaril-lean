module

public import Silmaril.SSA.ExpressionReflection.Inputs.Defs

public section

namespace SSA.ExpressionReflection.Proofs

open LexEquations Tm Observer

variable {S : Sig} {Γ Δ Θ : Ctx S} {A B C : S.Ty} {F : Fragment}
  {O : Observer F Δ C} {M : Model S}

theorem val_cons (i : Inputs Γ Δ) (v : Data Δ A) : (i.cons v).val = i.val.cons (reify A v) := by
  funext B x
  cases x <;> rfl

theorem val_push (i : Inputs Γ Δ) (ρ : Ren Δ Θ) : (i.push ρ).val = Subst.renR i.val ρ := by
  funext B x
  exact reify_move ρ B (i x)

theorem point_var (n : Naming M Δ) (i : Inputs Γ Δ) (x : Var Γ A) :
    M.interp.var x (point n i) = mapData n A (i x) := by
  induction x with
  | z => rfl
  | s x ih => exact ih (fun _ y => i (.s y))

theorem point_push (n : Naming M Θ) (i : Inputs Γ Δ) (ρ : Ren Δ Θ) :
    point n (i.push ρ) = point (n.pre ρ) i := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih =>
    exact congrArg₂ Prod.mk (ih (fun _ x => i (.s x))) (map_comp (fun _ x => ρ x) n A (i .z))

private def full (σ : Subst Γ Δ) : Subst (Γ ++ Δ) Δ :=
  fun A x => Var.appCases Γ (motive := fun _ => Tm S .pure Δ A) (fun y => σ y) Tm.var x

private theorem full_l (σ : Subst Γ Δ) : Subst.renL Ren.appL (full σ) = σ := by
  funext B x
  simp only [Subst.renL, Ren.appL, full, Var.appCases_appL]

private theorem full_r (σ : Subst Γ Δ) : Subst.renL (Ren.appR Γ) (full σ) = Subst.id Δ := by
  funext B x
  simp only [Subst.renL, Ren.appR, full, Var.appCases_appR, Subst.id]

private theorem full_cons (σ : Subst (A :: Γ) Δ) :
    full σ = (full (Subst.renL Ren.wk σ)).cons (σ .z) := by
  funext B x
  cases x <;> rfl

private theorem full_eq (σ τ : Subst Γ Δ)
    (h : ∀ ⦃A : S.Ty⦄ (x : Var Γ A), O.Agrees (σ x) (τ x))
    (a : Tm S .imp (Γ ++ Δ) C) (ha : F.fits a) :
    O.sees (a.subst (full σ)) = O.sees (a.subst (full τ)) := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih =>
    let s := Subst.renL Ren.wk σ
    let t := Subst.renL Ren.wk τ
    have e := h .z (a.subst (full s).lift) ((F.fits_subst a _).2 ha)
    rw [subst_lift_subst₁, subst_lift_subst₁] at e
    have f := ih s t (fun _ x => h (.s x)) (a.subst₁ ((τ .z).ren (Ren.appR Γ)))
      ((F.fits_subst a _).2 ha)
    simp only [subst_subst₁, subst_ren, full_r, subst_id, subst_lift_subst₁] at f
    rw [full_cons σ, full_cons τ]
    exact e.trans f

/-- Pointwise agreement on a finite context suffices for any simultaneous substitution. -/
theorem agrees_subst (σ τ : Subst Γ Δ)
    (h : ∀ ⦃A : S.Ty⦄ (x : Var Γ A), O.Agrees (σ x) (τ x))
    (a : Tm S .imp Γ C) (ha : F.fits a) :
    O.sees (a.subst σ) = O.sees (a.subst τ) := by
  simpa only [subst_ren, full_l] using full_eq σ τ h (a.ren Ren.appL) ((F.fits_ren _ _).2 ha)

private theorem select_subst {a b : Tm S .imp Δ C} (h : O.Distinct a b) (σ : Subst Γ Δ) :
    ∃ (Θ : Ctx S) (ρ : Ren Δ Θ) (P : Observer F Θ C) (i : Inputs Γ Θ),
      P.Extends O ρ ∧ P.Distinct (a.ren ρ) (b.ren ρ) ∧
      ∀ ⦃A : S.Ty⦄ (x : Var Γ A), P.Agrees ((σ x).ren ρ) (i.val x) := by
  induction Γ generalizing Δ with
  | nil =>
    exact ⟨Δ, Ren.id Δ, O, fun _ x => (nomatch x), extends_id _, by simpa only [ren_id] using h,
      fun _ x => nomatch x⟩
  | cons A Γ ih =>
    obtain ⟨Θ, ρ, P, i, e, k, u⟩ := ih h (Subst.renL Ren.wk σ)
    obtain ⟨Ξ, π, Q, v, f, m, w⟩ := select_data k ((σ .z).ren ρ)
    refine ⟨Ξ, ρ.comp π, Q, (i.push π).cons v, extends_comp e f, by simpa only [ren_ren] using m, ?_⟩
    rw [val_cons, val_push]
    intro B x
    cases x with
    | z => simpa only [ren_ren, Subst.cons] using w
    | s y => simpa only [ren_ren, Subst.cons, Subst.renR, Subst.renL, Ren.wk] using f.2 (u y)

/-- Every failure of expression equality persists in some observer on
open constructor data. The input types need not be finite. -/
theorem select_inputs {a b : Tm S .imp Γ C} (ha : F.fits a) (hb : F.fits b) (h : ¬ ExprEq F a b) :
    ∃ (Δ : Ctx S) (O : Observer F Δ C) (i : Inputs Γ Δ),
      O.Distinct (a.subst i.val) (b.subst i.val) := by
  let P : Observer F Γ C := ⟨ExprEq F a, fun e => propext ⟨(·.trans e), (·.trans e.symm)⟩⟩
  have k : P.Distinct a b := ⟨ha, hb, fun e => h (Eq.mp e (.refl a ha))⟩
  obtain ⟨Δ, ρ, O, i, _, m, w⟩ := select_subst k (Subst.id Γ)
  have g : ∀ ⦃A : S.Ty⦄ (x : Var Γ A), O.Agrees (Subst.ofRen ρ x) (i.val x) := by
    simpa only [Subst.ofRen, Subst.id, ren] using w
  refine ⟨Δ, O, i, (F.fits_subst _ _).2 ha, (F.fits_subst _ _).2 hb, ?_⟩
  rw [← agrees_subst _ _ g a ha, ← agrees_subst _ _ g b hb, subst_ofRen, subst_ofRen]
  exact m.ne

/-- Testing all open constructor substitutions is complete at each
fragment bound, including for expressions with iteration. -/
theorem constructor_tests {a b : Tm S .imp Γ C} (ha : F.fits a) (hb : F.fits b) :
    ExprEq F a b ↔ ∀ (Δ : Ctx S) (i : Inputs Γ Δ), ExprEq F (a.subst i.val) (b.subst i.val) := by
  constructor
  · exact fun e _ i => e.subst i.val
  · intro e
    by_contra h
    obtain ⟨Δ, O, i, k⟩ := select_inputs ha hb h
    exact k.ne (O.respects (e Δ i))

end SSA.ExpressionReflection.Proofs
