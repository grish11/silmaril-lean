module

public import Silmaril.Logic.Inst.Builders.Core.Defs
public import Silmaril.Logic.Institution.Observational.Sentence

/-! # Comparing WHILE programs over a category of signatures

The program functor supplies syntax and renaming. An individual model chooses
the observations, for example finite results or context-indexed traces.
-/

@[expose] public section

namespace Silmaril.Logic.WhileInstitution

open CategoryTheory
open Institution.Observational (Sentence)

universe u v u' v' w o

variable {Sign : Type u} [Category.{v} Sign]

/-- All assignments of sets of observations to programs over one signature. -/
abbrev Model (P : Sign ⥤ Type w) (O : Type o) (S : Sign) := P.obj S → Set O

/-- Renaming acts on both programs. Reduct tests the renamed program in the target model. -/
def plain (P : Sign ⥤ Type w) (O : Type o) : Silmaril.Inst.Plain Sign where
  Sen S := Sentence (P.obj S)
  map σ := Sentence.map (P.map σ)
  map_id S φ := by cases φ <;> simp [Sentence.map]
  map_comp σ τ φ := by cases φ <;> simp [Sentence.map]
  Mod := Model P O
  reduct σ M p := M (P.map σ p)
  reduct_id S M := funext fun p => congrArg M (P.map_id_apply S p)
  reduct_comp σ τ M := funext fun p => congrArg M (P.map_comp_apply σ τ p)
  Sat M φ := Sentence.Holds M φ
  sat_map _ _ φ := by cases φ <;> rfl

/-- The comparison institution with discrete model categories. -/
abbrev inst (P : Sign ⥤ Type w) (O : Type o) := (plain P O).toInst

variable {Sign' : Type u'} [Category.{v'} Sign']
  {P : Sign ⥤ Type w} {Q : Sign' ⥤ Type w}

/-- Translate programs along a natural encoding and pull target models back
by precomposition. No injectivity or concrete backend agreement is assumed. -/
def comorphism (O : Type o) (Φ : Sign ⥤ Sign') (encode : P ⟶ Φ ⋙ Q) :
    Silmaril.Inst.Comorphism (inst P O) (inst Q O) :=
  Silmaril.Inst.Comorphism.ofPlain (P := plain P O) (Q := plain Q O) Φ
    (fun S => Sentence.map (encode.app S))
    (fun S N p => N (encode.app S p))
    (fun _ _ φ => by cases φ <;> rfl)
    (fun σ φ => by cases φ <;> simp [plain, Sentence.map, encode.naturality_apply])
    (fun σ N => funext fun p => congrArg N (encode.naturality_apply σ p))

/-- Keep each outcome paired with its context so comparisons use the same
context on both sides. The caller chooses the contexts and how to run them. -/
def contextual {A C O : Type*} (run : C → A → Set O) (p : A) : Set (C × O) :=
  {co | co.2 ∈ run co.1 p}

end Silmaril.Logic.WhileInstitution
