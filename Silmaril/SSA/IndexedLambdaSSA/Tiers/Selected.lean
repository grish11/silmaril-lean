module

public import Silmaril.SSA.IndexedLambdaSSA.Institution.Presentation

/-! # Quotienting spellings without quotienting selected derivations -/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Tiers

open IndexedProducts (Split)

variable {X Y N : Type*}

/-- A concrete spelling and the chosen native evidence for its expansion. -/
structure Selected (s : Split X Y) (forget : N → Y) where
  term : X
  native : N
  agrees : s.expand term = forget native

/-- Every native witness can be quoted, even if forgetting witnesses is many-to-one. -/
def Selected.split (s : Split X Y) (forget : N → Y) : Split (Selected s forget) N where
  expand := Selected.native
  quote a := ⟨s.quote (forget a), a, s.expand_quote _⟩
  expand_quote _ := rfl

theorem Selected.class_eq_iff {s : Split X Y} {forget : N → Y} (a b : Selected s forget) :
    (Selected.split s forget).classOf a = (Selected.split s forget).classOf b ↔ a.native = b.native :=
  (Selected.split s forget).classOf_eq_iff a b

variable {I : Type*} {R B : I → Type*} (s : ∀ i, Split (R i) (B i))

/-- The common judgment is retained. Each endpoint is quotiented separately. -/
abbrev Equation := Σ i, (s i).Classes × (s i).Classes

def equations : Equation s ≃ (Σ i, B i × B i) :=
  Equiv.sigmaCongrRight fun i => Equiv.prodCongr (s i).equiv (s i).equiv

def equate {i : I} (a b : R i) : Equation s := ⟨i, (s i).classOf a, (s i).classOf b⟩

end Silmaril.SSA.IndexedLambdaSSA.Tiers
