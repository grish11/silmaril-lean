module

public import Silmaril.SSA.SequentialFoundations.Action.Defs
import Silmaril.Proofs.SSA.SequentialFoundations.Action

/-! # Centrality and coherence of the action on Krishnaswami's Freyd arrows -/

@[expose] public section

namespace SSA.SequentialFoundations

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open CategoryTheory.BraidedCategory (braiding)

universe u v w
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  [SymmetricCategory V] (F : Freyd.{w} V) {A B C D E : V}

attribute [local instance] tensor

theorem actRight_J (f : A ⟶ B) (X : V) : actRight F (F.J f) X = F.J (f ▷ X) :=
  Proofs.actRight_J F f X

theorem actRight_comp (f : F.Hom A B) (g : F.Hom B C) (X : V) :
    actRight F (F.comp f g) X = F.comp (actRight F f X) (actRight F g X) :=
  Proofs.actRight_comp F f g X

theorem actRight_natural (f : F.Hom A B) (u : C ⟶ D) :
    F.comp (actRight F f C) (F.J (B ◁ u)) = F.comp (F.J (A ◁ u)) (actRight F f D) :=
  Proofs.actRight_natural F f u

/-- Both native centrality squares hold against arbitrary computations. -/
theorem pure_central (f : A ⟶ B) : PremonoidalCategory.IsCentral ((includePure F).map f) :=
  Proofs.pure_central F f

/-- The action extends to the native premonoidal structure, without bifunctoriality. -/
instance : PremonoidalCategory (Computation F) where
  toMonoidalCategoryStruct := tensor F
  tensorHom_def _ _ := rfl
  whiskerLeft_id X Y := by
    change F.act X.val (F.J (𝟙 Y.val)) = F.J (𝟙 _)
    rw [F.act_J, whiskerLeft_id]
  whiskerLeft_comp X {_ _ _} f g := F.act_comp X.val f g
  id_whiskerRight X Y := by
    change actRight F (F.J (𝟙 X.val)) Y.val = F.J (𝟙 _)
    rw [actRight_J, id_whiskerRight]
  comp_whiskerRight f g X := actRight_comp F f g X.val
  associator_central X Y Z := pure_central F (α_ X.val Y.val Z.val).hom
  leftUnitor_central X := pure_central F (λ_ X.val).hom
  rightUnitor_central X := pure_central F (ρ_ X.val).hom
  associator_naturality_left f X Y := by exact Proofs.assoc_left F f X.val Y.val
  associator_naturality_middle X {_ _} f Y := by exact Proofs.assoc_middle F X.val f Y.val
  associator_naturality_right X Y {_ _} f := F.act_assoc X.val Y.val f
  leftUnitor_naturality f := F.act_unit f
  rightUnitor_naturality f := by exact Proofs.unit_right F f
  pentagon W X Y Z := by exact Proofs.pentagon F W.val X.val Y.val Z.val
  triangle X Y := by exact Proofs.triangle F X.val Y.val

instance : SymmetricPremonoidalCategory (Computation F) where
  braiding X Y := (includePure F).mapIso (braiding X.val Y.val)
  naturality_left f X := by exact Proofs.braid_left F f X.val
  naturality_right X {_ _} f := by exact Proofs.braid_right F X.val f
  hexagon_forward X Y Z := by exact Proofs.hexagon_forward F X.val Y.val Z.val
  hexagon_reverse X Y Z := by exact Proofs.hexagon_reverse F X.val Y.val Z.val
  braiding_central X Y := pure_central F (braiding X.val Y.val).hom
  symmetry X Y := by
    change F.comp (F.J (braiding X.val Y.val).hom) (F.J (braiding Y.val X.val).hom) = F.J (𝟙 _)
    rw [← F.J_comp, SymmetricCategory.symmetry]

/-- The tensor comparison and the unit comparison are identities. -/
instance : FreydCategory (includePure F) where
  unitIso := Iso.refl _
  tensorIso _ _ := Iso.refl _
  tensor_naturality_left f Z := by
    simp +instances
    exact actRight_J F f Z
  tensor_naturality_right X {_ _} f := by
    simp +instances
    exact F.act_J X f
  associativity _ _ _ := by simp +instances; rfl
  left_unitality _ := by simp +instances; rfl
  right_unitality _ := by simp +instances; rfl
  map_central := pure_central F
  braiding _ _ := by simp +instances; rfl
  obj_bijective := ⟨fun _ _ h => congrArg Computation.val h, fun X => ⟨X.val, rfl⟩⟩

end SSA.SequentialFoundations
