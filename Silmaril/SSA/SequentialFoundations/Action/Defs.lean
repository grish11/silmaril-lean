module

public import Silmaril.SSA.Krishnaswami.Cat.FreydToIndexed.Thms
public import Silmaril.Semantics.Categories.Thms

/-!
# From an action to the two sequential tensors

New Silmaril construction for Neel Krishnaswami, *ssa-v2*, notes/proofs.md
§§1.3–1.6. See NOTICES/KrishnaswamiSSA. No symmetry of *effects* is assumed.
-/

@[expose] public section

namespace SSA.SequentialFoundations

open CategoryTheory MonoidalCategory

universe u v w
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  (F : Freyd.{w} V)

/-- Objects of the ordinary category of computations. -/
structure Computation (F : Freyd.{w} V) where
  val : V

instance : Category.{w} (Computation F) where
  Hom A B := F.Hom A.val B.val
  id A := F.J (𝟙 A.val)
  comp := F.comp
  id_comp := F.id_comp
  comp_id := F.comp_id
  assoc := F.assoc

/-- The pure inclusion is bijective on objects. Its maps need not be injective. -/
@[implicit_reducible] def includePure : V ⥤ Computation F where
  obj A := ⟨A⟩
  map := F.J
  map_id _ := rfl
  map_comp := F.J_comp

variable [SymmetricCategory V]
open CategoryTheory.BraidedCategory (braiding)

/-- Conjugate the action by the symmetry of the value product. -/
def actRight {A B : V} (f : F.Hom A B) (D : V) : F.Hom (A ⊗ D) (B ⊗ D) :=
  F.comp (F.J (braiding A D).hom) (F.comp (F.act D f) (F.J (braiding D B).hom))

/-- The tensor on objects comes from V. The tensor on arrows runs the left one first. -/
@[instance_reducible] def tensor : MonoidalCategoryStruct (Computation F) where
  tensorObj A B := ⟨A.val ⊗ B.val⟩
  tensorUnit := ⟨𝟙_ V⟩
  whiskerLeft A {_ _} f := F.act A.val f
  whiskerRight f A := actRight F f A.val
  tensorHom {_ B C _} f g := F.comp (actRight F f C.val) (F.act B.val g)
  leftUnitor A := (includePure F).mapIso (λ_ A.val)
  rightUnitor A := (includePure F).mapIso (ρ_ A.val)
  associator A B C := (includePure F).mapIso (α_ A.val B.val C.val)

end SSA.SequentialFoundations
