module

public import Silmaril.Calculi.Forth.Institution.Defs
public import Silmaril.Logic.Institution.Morphism
public import Mathlib.CategoryTheory.Discrete.Basic

/-! # Change of alphabet for Forth equations and refinements -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Institution

open CategoryTheory Silmaril.Logic.Institution

universe u
variable {X Y Z : Alphabet} {T : Type u} {sig : T → Alphabet} (B : Observation sig)

theorem translate_id (X : Alphabet) : translate (𝟙 X) = id := by
  rw [translate, show Alphabet.mapCode (𝟙 X) = id from funext Alphabet.mapCode_id,
    Observational.Sentence.map_id]

theorem translate_comp (σ : X ⟶ Y) (τ : Y ⟶ Z) :
    translate (σ ≫ τ) = translate τ ∘ translate σ := by
  unfold translate
  rw [Observational.Sentence.map_comp, show Alphabet.mapCode (σ ≫ τ) =
    Alphabet.mapCode τ ∘ Alphabet.mapCode σ from funext (Alphabet.mapCode_comp σ τ)]

namespace Model

theorem semantics_reduct (σ : X ⟶ Y) (M : Model Y sig) {C : Type*} [Category* C]
    (F : Programs (sig M.target) ⥤ C) :
    (M.reduct σ).semantics F = rename σ ⋙ M.semantics F := by
  change rename (σ ≫ M.names) ⋙ F = rename σ ⋙ rename M.names ⋙ F
  rw [rename_comp, Functor.assoc]

@[simp] theorem behavior_concrete (t : T) (ws : List (sig t).Word) :
    (concrete sig t).behavior B ws = B.behavior t ws :=
  congrArg (B.behavior t) (Alphabet.mapCode_id ws)

theorem behavior_reduct (σ : X ⟶ Y) (M : Model Y sig) (ws : List X.Word) :
    (M.reduct σ).behavior B ws = M.behavior B (Alphabet.mapCode σ ws) :=
  congrArg (B.behavior M.target) (Alphabet.mapCode_comp σ M.names ws)

theorem satisfaction (σ : X ⟶ Y) (M : Model Y sig) (φ : Sentence X) :
    M.Sat B (translate σ φ) ↔ (M.reduct σ).Sat B φ := by
  cases φ <;> simp only [translate, Observational.Sentence.map, Sat,
    Observational.Sentence.Holds, behavior_reduct] <;> rfl

end Model

namespace Observation

def room (X : Alphabet) : Room.{0, u, u} :=
  ⟨Sentence X, Cat.of (Discrete (Model X sig)), fun M => M.as.Sat B⟩

def corridor (σ : X ⟶ Y) : B.room X ⟶ B.room Y :=
  ⟨translate σ, Discrete.functor (fun M => Discrete.mk (Model.reduct σ M)),
    fun M φ => Model.satisfaction B σ M.as φ⟩

def rooms : Alphabet ⥤ Room.{0, u, u} where
  obj := B.room
  map := B.corridor
  map_id X := Corridor.ext (translate_id X) (Discrete.functor_ext fun _ => rfl)
  map_comp σ τ := Corridor.ext (translate_comp σ τ) (Discrete.functor_ext fun _ => rfl)

/-- The family of models can be restricted to a dialect or include all machines. -/
def institution : Inst.{1, 0, 0, u, u} where
  Sign := Alphabet
  I := B.rooms

end Observation

def legacyInstitution := legacy.institution

end Silmaril.Calculi.Forth.Institution
