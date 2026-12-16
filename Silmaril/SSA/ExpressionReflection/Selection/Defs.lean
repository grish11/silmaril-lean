module

public import Silmaril.SSA.ExpressionReflection.Observation.Thms

/-! Constructor decompositions relative to a distinguishing observation. -/

@[expose] public section

namespace SSA.ExpressionReflection

open LexEquations

variable {S : Sig} {Γ : Ctx S} {C : S.Ty} {F : Fragment}

/-- A witness that the terms are distinguishable at the original proof bound. -/
structure Observer.Distinct (O : Observer F Γ C) (a b : Tm S .imp Γ C) : Prop where
  fst : F.fits a
  snd : F.fits b
  ne : O.sees a ≠ O.sees b

end SSA.ExpressionReflection
