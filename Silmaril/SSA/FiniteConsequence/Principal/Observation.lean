module

public import Silmaril.SSA.FiniteConsequence.Principal.Bounds

/-! # Pointwise convergence on sets of inputs -/

@[expose] public section

namespace Silmaril.SSA.FiniteConsequence.Principal

open Filter

universe u v
variable {D A : Type u} {J : Type v}

/-- Returns never change. For each input set, smallness eventually
agrees. The bound may depend on the set. -/
structure Observations (l : Filter J) (f : Arrow D A) (F : J → Arrow D A) : Prop where
  returns : ∀ i, (F i).ret = f.ret
  sets : ∀ X, ∀ᶠ i in l, (F i).small X ↔ f.small X

/-- Align the context objects in interpretations with the same sorts.
The return object is already definitionally the same. -/
def Approximates (l : Filter J) {E : J → Type u} (f : ideals.Hom D A)
    (F : ∀ i, model.Hom (E i) A) : Prop :=
  ∃ G : J → Arrow D A, Observations l f G ∧ ∀ i, HEq (G i) (F i).val

end Silmaril.SSA.FiniteConsequence.Principal
