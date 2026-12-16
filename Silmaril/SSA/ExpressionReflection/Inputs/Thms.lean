module

public import Silmaril.SSA.ExpressionReflection.Inputs.Defs
import Silmaril.Proofs.SSA.ExpressionReflection.Inputs

/-! Testing open constructor substitutions is complete at each expression bound. -/

public section

namespace SSA.ExpressionReflection

open LexEquations Tm Observer

variable {S : Sig} {Γ Δ Θ : Ctx S} {A B C : S.Ty} {F : Fragment}
  {O : Observer F Δ C} {M : Model S}

theorem val_cons (i : Inputs Γ Δ) (v : Data Δ A) : (i.cons v).val = i.val.cons (reify A v) :=
  Proofs.val_cons i v

theorem val_push (i : Inputs Γ Δ) (ρ : Ren Δ Θ) : (i.push ρ).val = Subst.renR i.val ρ :=
  Proofs.val_push i ρ

theorem point_var (n : Naming M Δ) (i : Inputs Γ Δ) (x : Var Γ A) :
    M.interp.var x (point n i) = mapData n A (i x) :=
  Proofs.point_var n i x

theorem point_push (n : Naming M Θ) (i : Inputs Γ Δ) (ρ : Ren Δ Θ) :
    point n (i.push ρ) = point (n.pre ρ) i :=
  Proofs.point_push n i ρ

/-- Pointwise agreement on a finite context suffices for any simultaneous substitution. -/
theorem agrees_subst (σ τ : Subst Γ Δ)
    (h : ∀ ⦃A : S.Ty⦄ (x : Var Γ A), O.Agrees (σ x) (τ x))
    (a : Tm S .imp Γ C) (ha : F.fits a) :
    O.sees (a.subst σ) = O.sees (a.subst τ) :=
  Proofs.agrees_subst σ τ h a ha

/-- Every failure of expression equality persists in some observer on
open constructor data. The input types need not be finite. -/
theorem select_inputs {a b : Tm S .imp Γ C} (ha : F.fits a) (hb : F.fits b) (h : ¬ ExprEq F a b) :
    ∃ (Δ : Ctx S) (O : Observer F Δ C) (i : Inputs Γ Δ),
      O.Distinct (a.subst i.val) (b.subst i.val) :=
  Proofs.select_inputs ha hb h

/-- Testing all open constructor substitutions is complete at each
fragment bound, including for expressions with iteration. -/
theorem constructor_tests {a b : Tm S .imp Γ C} (ha : F.fits a) (hb : F.fits b) :
    ExprEq F a b ↔ ∀ (Δ : Ctx S) (i : Inputs Γ Δ), ExprEq F (a.subst i.val) (b.subst i.val) :=
  Proofs.constructor_tests ha hb

end SSA.ExpressionReflection
