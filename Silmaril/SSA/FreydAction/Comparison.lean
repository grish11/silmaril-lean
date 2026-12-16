module

public import Silmaril.SSA.FreydAction.Model
public import Mathlib.CategoryTheory.Adjunction.Limits

/-! # Equivalence of computation categories over the value category -/

@[expose] public section

namespace SSA.FreydAction

open CategoryTheory PremonoidalCategory
open scoped MonoidalCategory

universe u v s w
variable {V : Type u} {C : Type s} [Category.{v} V] [Category.{w} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  {J : V ⥤ C} [FreydCategory J] {A B D : V}

local notation "T" => Functor.StrongPremonoidal.tensorIso (J := J)
local notation "U" => Functor.StrongPremonoidal.unitIso (J := J)

open SequentialFoundations (Computation includePure)
open Limits

variable [Distributive V] {F : Freyd.{w} V}

namespace Representation

variable (E : Representation J F)

/-- Realize every computation at the object assigned by the native pure functor. -/
def functor : Computation F ⥤ C where
  obj X := J.obj X.val
  map f := E.hom _ _ f
  map_id _ := (E.map_pure _).trans (J.map_id _)
  map_comp f g := E.map_comp f g

theorem overBase : includePure F ⋙ E.functor = J :=
  Functor.hext (fun _ => rfl) (fun _ _ f => heq_of_eq (E.map_pure f))

def fullyFaithful : E.functor.FullyFaithful where
  preimage f := (E.hom _ _).symm f
  map_preimage f := (E.hom _ _).apply_symm_apply f
  preimage_map f := (E.hom _ _).symm_apply_apply f

theorem obj_bijective : Function.Bijective E.functor.obj :=
  (FreydCategory.obj_bijective (J := J)).comp
    (show Function.Bijective (Computation.val : Computation F → V) from
      ⟨fun _ _ h => congrArg Computation.mk h, fun a => ⟨⟨a⟩, rfl⟩⟩)

instance : E.functor.IsEquivalence where
  faithful := E.fullyFaithful.faithful
  full := E.fullyFaithful.full
  essSurj := ⟨fun Y => by
    obtain ⟨X, rfl⟩ := E.obj_bijective.2 Y
    exact ⟨X, ⟨Iso.refl _⟩⟩⟩

/-- Includes an inverse functor, natural unit and counit, and the triangle identities. -/
noncomputable def equivalence : Computation F ≌ C := E.functor.asEquivalence

include E in
/-- Binary and nullary coproduct preservation is necessary for this presentation. -/
theorem preservesSums : PreservesFiniteCoproducts J := by
  have := SequentialFoundations.preservesSums F
  rw [← E.overBase]
  infer_instance

/-- These are exactly the native comparison maps, now between computation categories. -/
def unitIso : 𝟙_ C ≅ E.functor.obj (𝟙_ (Computation F)) := U

def tensorIso (X Y : Computation F) :
    E.functor.obj X ⊗ E.functor.obj Y ≅ E.functor.obj (X ⊗ Y) :=
  T X.val Y.val

end Representation
end SSA.FreydAction
