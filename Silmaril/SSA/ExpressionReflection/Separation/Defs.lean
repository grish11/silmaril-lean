module

public import Silmaril.SSA.ExpressionReflection.Evaluation.Thms

/-! Compare terms in possibly different contexts at the same answer type. -/

@[expose] public section

namespace SSA.ExpressionReflection

open LexEquations

variable {S : Sig} {Γ Δ Θ : Ctx S} {C : S.Ty}

/-- Agreement at two open inputs in every realization of a partial interpretation. -/
def Same (t : Table Θ) (i : Inputs Γ Θ) (j : Inputs Δ Θ)
    (a : Tm S .imp Γ C) (b : Tm S .imp Δ C) : Prop :=
  ∀ (M : Model S) (n : Realizes M t), eval n.name i a = eval n.name j b

/-- Any syntactic distinction surviving a partial interpretation is
observable in some total model extending that interpretation. -/
def Separates (F : Fragment) (a : Tm S .imp Γ C) (b : Tm S .imp Δ C) : Prop :=
  ∀ {Θ : Ctx S} (O : Observer F Θ C) (t : Table Θ) (i : Inputs Γ Θ) (j : Inputs Δ Θ),
    t.Valid O → O.Distinct (a.subst i.val) (b.subst j.val) → ¬ Same t i j a b

end SSA.ExpressionReflection
