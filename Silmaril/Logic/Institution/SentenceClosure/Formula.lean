module

public import Silmaril.Logic.Institution.SentenceClosure.Basic

/-!
# Free finite positive formulas over institution sentences

`Fragments.Positive` is the existing type of finite trees. Flattening
substitutes each formula for its atom and preserves the surrounding tree.
The unit, multiplication and renaming laws below are equalities of trees.
Logical operations have their order properties only in the semantic preorder.
-/

@[expose] public section

namespace Silmaril.Logic.Fragments.Positive

universe w
variable {A B : Type w}

/-- Substitute the inner trees, without normalization. -/
def flatten : Positive (Positive A) → Positive A
  | .atom p => p
  | .truth => .truth
  | .falsehood => .falsehood
  | .conj p q => .conj p.flatten q.flatten
  | .disj p q => .disj p.flatten q.flatten

@[simp] theorem flatten_atom (p : Positive A) : flatten (.atom p) = p := rfl

@[simp] theorem flatten_map_atom (p : Positive A) : (p.map atom).flatten = p := by
  induction p <;> simp_all only [map, flatten]

theorem flatten_natural (f : A → B) (p : Positive (Positive A)) :
    (p.map (map f)).flatten = p.flatten.map f := by
  induction p <;> simp_all only [map, flatten]

theorem flatten_assoc (p : Positive (Positive (Positive A))) :
    (p.map flatten).flatten = p.flatten.flatten := by
  induction p <;> simp_all only [map, flatten]

theorem eval_flatten (V : A → Prop) (p : Positive (Positive A)) :
    p.flatten.eval V ↔ p.eval (eval V) := by
  induction p <;> simp_all only [eval, flatten]

end Silmaril.Logic.Fragments.Positive

namespace Silmaril.Logic.Institution.SentenceClosure

open Fragments (Positive)
universe w u v m₁ m₂

/-- The same positive fragment for all choices of model universes. -/
abbrev positiveSyntax : Syntax.{w,w} := ofFragment Fragments.positive

/-- Multiplication is a natural, satisfaction-preserving comparison. -/
def flattenComparison :
    Comparison (positiveSyntax.comp positiveSyntax) positiveSyntax.{w} :=
  ⟨Positive.flatten, Positive.flatten_natural, Positive.eval_flatten⟩

variable (A : Inst.{u,v,w,m₁,m₂})

/-- Include the base sentences as atoms, with the identity on models. -/
def positiveUnit : Inst.CoHom A (positiveSyntax.inst A) :=
  (ofTranslation Fragments.atomPositive).coHom A

/-- Collapse two successive lifts over the same signatures and models. -/
def positiveMul :
    Inst.CoHom (positiveSyntax.inst (positiveSyntax.inst A)) (positiveSyntax.inst A) :=
  flattenComparison.coHom A

variable (R : Room.{w,m₁,m₂})

theorem atom_entails_iff (Γ : Set R.Sen) (p : R.Sen) :
    R.Entails Γ p ↔ (positiveSyntax.room R).Entails (Positive.atom '' Γ) (.atom p) :=
  (ofTranslation Fragments.atomPositive).entails_iff R Γ p

theorem flatten_entails_iff (Γ : Set (Positive (Positive R.Sen))) (p : Positive (Positive R.Sen)) :
    (positiveSyntax.room (positiveSyntax.room R)).Entails Γ p ↔
      (positiveSyntax.room R).Entails (Positive.flatten '' Γ) p.flatten :=
  flattenComparison.entails_iff R Γ p

section Order

variable (p q r : Positive R.Sen)

abbrev positiveLE : Positive R.Sen → Positive R.Sen → Prop :=
  (sentencePreorder (positiveSyntax.room R)).le

theorem le_truth : positiveLE R p .truth := fun _ _ => trivial

theorem falsehood_le : positiveLE R .falsehood p := fun _ h => h.elim

theorem le_conj_iff : positiveLE R r (.conj p q) ↔ positiveLE R r p ∧ positiveLE R r q :=
  ⟨fun h => ⟨fun M hr => (h M hr).1, fun M hr => (h M hr).2⟩,
    fun h M hr => ⟨h.1 M hr, h.2 M hr⟩⟩

theorem disj_le_iff : positiveLE R (.disj p q) r ↔ positiveLE R p r ∧ positiveLE R q r :=
  ⟨fun h => ⟨fun M hp => h M (.inl hp), fun M hq => h M (.inr hq)⟩,
    fun h M hpq => hpq.elim (h.1 M) (h.2 M)⟩

/-- Even without atoms, equivalent sentences can have distinct trees. -/
theorem truth_conj_truth :
    positiveLE R .truth (.conj .truth .truth) ∧ positiveLE R (.conj .truth .truth) .truth ∧
      (Positive.truth : Positive R.Sen) ≠ .conj .truth .truth :=
  ⟨fun _ h => ⟨h, h⟩, fun _ h => h.1, fun h => nomatch h⟩

end Order
end Silmaril.Logic.Institution.SentenceClosure
