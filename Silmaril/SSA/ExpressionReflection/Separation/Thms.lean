module

public import Silmaril.SSA.ExpressionReflection.Separation.Defs
import Silmaril.Proofs.SSA.ExpressionReflection.Separation

/-! Completeness of the original loop-free expression rules for action trees. -/

public section

namespace SSA.ExpressionReflection

open LexEquations

variable {S : Sig} {Γ Δ : Ctx S} {C : S.Ty} {F : Fragment}
  {a : Tm S .imp Γ C} {b : Tm S .imp Δ C}

/-- Every distinction between focused computations survives in a
total model. The two input contexts may be different. -/
theorem focus_separates (u : Focus a) (v : Focus b) : Separates F a b :=
  Proofs.focus_separates u v

/-- Equality in all action-tree models entails a derivation at the
original bound. Only the two endpoints need to be loop-free. -/
theorem complete {a b : Tm S .imp Γ C} (hn : F ≠ .iter) (ha : F.fits a) (hb : F.fits b)
    (h : ∀ M : Model S, M.interp.interp a = M.interp.interp b) : ExprEq F a b :=
  Proofs.complete hn ha hb h

/-- Every failure of loop-free equality is witnessed at an actual input
by unequal trees in a total interpretation of the same signature. -/
theorem separate {a b : Tm S .imp Γ C} (hn : F ≠ .iter) (ha : F.fits a) (hb : F.fits b)
    (h : ¬ ExprEq F a b) :
    ∃ (M : Model S) (γ : M.interp.ctx Γ), M.interp.interp a γ ≠ M.interp.interp b γ :=
  Proofs.separate hn ha hb h

end SSA.ExpressionReflection
