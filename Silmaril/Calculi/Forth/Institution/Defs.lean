module

public import Silmaril.Calculi.Forth.Maps.Thms
public import Silmaril.Logic.Institution.Observational.Sentence
public import Mathlib.CategoryTheory.Category.Cat

/-! # Categories of abstract Forth programs and their interpretations -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Institution

open CategoryTheory Silmaril.Logic.Institution

variable {X Y Z : Alphabet}

/-- The untyped interface. Every list of words is an arrow. -/
inductive Programs (X : Alphabet) : Type where
  | stack

instance : Category (Programs X) where
  Hom _ _ := List X.Word
  id _ := []
  comp f g := f ++ g
  id_comp _ := rfl
  comp_id := List.append_nil
  assoc := List.append_assoc

abbrev arrow (ws : List X.Word) : (Programs.stack : Programs X) ⟶ .stack := ws

/-- Extend a semantics or compiler respecting empty code and concatenation. -/
def interpret (X : Alphabet) {C : Type*} [Category* C] (obj : C)
    (eval : List X.Word → (obj ⟶ obj))
    (empty : eval [] = 𝟙 obj) (append : ∀ f g, eval (f ++ g) = eval f ≫ eval g) :
    Programs X ⥤ C where
  obj _ := obj
  map := eval
  map_id _ := empty
  map_comp := append

def rename (σ : X ⟶ Y) : Programs X ⥤ Programs Y :=
  interpret X .stack (fun ws => arrow (Alphabet.mapCode σ ws)) rfl (Alphabet.mapCode_append σ)

theorem rename_id (X : Alphabet) : rename (𝟙 X) = 𝟭 (Programs X) := by
  apply Functor.hext
  · rintro ⟨⟩; rfl
  · rintro ⟨⟩ ⟨⟩ f; exact heq_of_eq (Alphabet.mapCode_id f)

theorem rename_comp (σ : X ⟶ Y) (τ : Y ⟶ Z) : rename (σ ≫ τ) = rename σ ⋙ rename τ :=
  Functor.hext (fun _ => rfl) (fun _ _ f => heq_of_eq (Alphabet.mapCode_comp σ τ f))

def categories : Alphabet ⥤ Cat.{0, 0} where
  obj X := Cat.of (Programs X)
  map σ := (rename σ).toCatHom
  map_id X := congrArg Functor.toCatHom (rename_id X)
  map_comp σ τ := congrArg Functor.toCatHom (rename_comp σ τ)

abbrev Sentence (X : Alphabet) := Observational.Sentence (List X.Word)

def translate (σ : X ⟶ Y) : Sentence X → Sentence Y :=
  Observational.Sentence.map (Alphabet.mapCode σ)

universe u w
variable {T : Type u} {sig : T → Alphabet}

/-- A public alphabet interpreted in one concrete member of a family.
The target can have private names, primitives and recursive dictionary bodies. -/
structure Model (X : Alphabet) (sig : T → Alphabet) where
  target : T
  names : X ⟶ sig target

def Model.concrete (sig : T → Alphabet) (t : T) : Model (sig t) sig := ⟨t, 𝟙 _⟩

def Model.reduct (σ : X ⟶ Y) (M : Model Y sig) : Model X sig := ⟨M.target, σ ≫ M.names⟩

def Model.semantics (M : Model X sig) {C : Type*} [Category* C]
    (F : Programs (sig M.target) ⥤ C) : Programs X ⥤ C :=
  rename M.names ⋙ F

/-- The observations of concrete code. An observation may include its input.
Keeping this separate from name interpretation allows multiple readings of the same models. -/
structure Observation (sig : T → Alphabet) where
  Result : T → Type w
  behavior : (t : T) → List (sig t).Word → Set (Result t)

def Model.behavior (M : Model X sig) (B : Observation sig) (ws : List X.Word) :
    Set (B.Result M.target) :=
  B.behavior M.target (Alphabet.mapCode M.names ws)

def Model.Sat (M : Model X sig) (B : Observation sig) : Sentence X → Prop :=
  Observational.Sentence.Holds (M.behavior B)

/-- Legacy Forth observations retain the whole input and success stack.
Only the fault tag survives an error in this machine. -/
def legacy : Observation Presentation.sig where
  Result t := List t.sig.Atom × Outcome t.sig.Atom
  behavior t ws := {io | Eval t.machine ⟨ws, io.1, []⟩ io.2}

end Silmaril.Calculi.Forth.Institution
