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

/-- In a possible context, distinct effectful call symbols can never
be identified, regardless of how their continuations behave. -/
theorem first_call {f g : S.EOp} {x : Var Γ (S.esrc f)} {y : Var Γ (S.esrc g)}
    {k : Tm S .imp (S.etrg f :: Γ) C} {l : Tm S .imp (S.etrg g :: Γ) C}
    (h : Possible Γ) (e : Eqv (.let_ (.eop f (.var x)) k) (.let_ (.eop g (.var y)) l)) :
    f = g :=
  Proofs.first_call h e

end SSA.ExpressionReflection
