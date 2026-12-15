module

public import Silmaril.Logic.WhileInstitution.Defs
public import Silmaril.Logic.WhileInstitution.Effects.Defs

/-! # Program comparisons and questions about sets of names -/

@[expose] public section

namespace Silmaril.Logic.WhileInstitution.Enriched

open CategoryTheory
open Silmaril.Logic.Institution

universe u v w o

/-- The first three constructors describe syntax. The last three describe
the executions admitted by a particular semantics. -/
inductive Property where
  | occurs
  | syntactic (kind : Effects.Kind)
  | warning
  | may (kind : Effects.Kind)
  | must (kind : Effects.Kind)
  | mayRace

/-- The abstract institution allows arbitrary assignments in both fields. -/
structure Model (P : Type w) (N : Type) (O : Type o) where
  outcomes : P → Set O
  names : P → Property → Set N

/-- A singleton in `all` tests membership. Neither set probe constrains
names outside the supplied set. -/
inductive Sentence (P : Type w) (N : Type) where
  | compare (φ : Observational.Sentence P)
  | all (p : P) (k : Property) (xs : Set N)
  | disjoint (p : P) (k : Property) (xs : Set N)

variable {P Q : Type w} {N R : Type} {O : Type o}

def Sentence.map (f : P → Q) (g : N → R) : Sentence P N → Sentence Q R
  | .compare φ => .compare (φ.map f)
  | .all p k xs => .all (f p) k (g '' xs)
  | .disjoint p k xs => .disjoint (f p) k (g '' xs)

/-- Precompose program observations and take inverse images of name sets. -/
def Model.pull (f : P → Q) (g : N → R) (M : Model Q R O) : Model P N O where
  outcomes p := M.outcomes (f p)
  names p k := g ⁻¹' M.names (f p) k

def Model.Holds (M : Model P N O) : Sentence P N → Prop
  | .compare φ => φ.Holds M.outcomes
  | .all p k xs => xs ⊆ M.names p k
  | .disjoint p k xs => xs ⊆ (M.names p k)ᶜ

theorem holds_map (f : P → Q) (g : N → R) (M : Model Q R O) (φ : Sentence P N) :
    M.Holds (φ.map f g) ↔ (M.pull f g).Holds φ := by
  cases φ with
  | compare ψ => cases ψ <;> rfl
  | all | disjoint => exact Set.image_subset_iff

variable {Sign : Type u} [Category.{v} Sign]

/-- No injectivity or surjectivity is required of either functor. -/
def plain (P : Sign ⥤ Type w) (N : Sign ⥤ Type) (O : Type o) :
    Silmaril.Inst.Plain Sign where
  Sen S := Sentence (P.obj S) (N.obj S)
  map σ := Sentence.map (P.map σ) (N.map σ)
  map_id S φ := by
    cases φ with
    | compare ψ => cases ψ <;> simp [Sentence.map, Observational.Sentence.map]
    | all | disjoint => simp [Sentence.map]
  map_comp σ τ φ := by
    cases φ with
    | compare ψ => cases ψ <;> simp [Sentence.map, Observational.Sentence.map]
    | all | disjoint => simp [Sentence.map, Set.image_image]
  Mod S := Model (P.obj S) (N.obj S) O
  reduct σ := Model.pull (P.map σ) (N.map σ)
  reduct_id S M := by rw [P.map_id, N.map_id]; rfl
  reduct_comp σ τ M := by rw [P.map_comp, N.map_comp]; rfl
  Sat := Model.Holds
  sat_map σ M φ := holds_map (P.map σ) (N.map σ) M φ

abbrev inst (P : Sign ⥤ Type w) (N : Sign ⥤ Type) (O : Type o) :=
  (plain P N O).toInst

/-- Include comparison sentences and forget the name observations of models. -/
def comparisons (P : Sign ⥤ Type w) (N : Sign ⥤ Type) (O : Type o) :
    Silmaril.Inst.Comorphism (WhileInstitution.inst P O) (inst P N O) :=
  Silmaril.Inst.Comorphism.ofPlain (P := WhileInstitution.plain P O) (Q := plain P N O)
    (𝟭 Sign) (fun _ => Sentence.compare) (fun _ M => M.outcomes)
    (fun _ _ _ => Iff.rfl) (fun _ _ => rfl) (fun _ _ => rfl)

end Silmaril.Logic.WhileInstitution.Enriched
