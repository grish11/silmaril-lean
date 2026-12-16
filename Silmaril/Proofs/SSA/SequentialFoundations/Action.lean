module

public import Silmaril.SSA.SequentialFoundations.Action.Defs

/-! # Centrality and coherence of the action on Krishnaswami's Freyd arrows -/

@[expose] public section

namespace SSA.SequentialFoundations.Proofs

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open CategoryTheory.BraidedCategory (braiding)

universe u v w
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  [SymmetricCategory V] (F : Freyd.{w} V) {A B C D E : V}

attribute [local instance] tensor

theorem actRight_J (f : A ⟶ B) (X : V) : actRight F (F.J f) X = F.J (f ▷ X) := by
  unfold actRight
  rw [F.act_J, ← F.J_comp, ← F.J_comp]
  congr 1
  ext <;> simp

theorem actRight_comp (f : F.Hom A B) (g : F.Hom B C) (X : V) :
    actRight F (F.comp f g) X = F.comp (actRight F f X) (actRight F g X) := by
  simp [actRight, F.act_comp, F.assoc, F.J_comp_comp, F.id_comp]

theorem actRight_natural (f : F.Hom A B) (u : C ⟶ D) :
    F.comp (actRight F f C) (F.J (B ◁ u)) = F.comp (F.J (A ◁ u)) (actRight F f D) := by
  have l : A ◁ u ≫ (braiding A D).hom = (braiding A C).hom ≫ u ▷ A := by ext <;> simp
  have r : (braiding C B).hom ≫ B ◁ u = u ▷ B ≫ (braiding D B).hom := by ext <;> simp
  simp only [actRight, F.assoc, F.J_comp_comp, ← F.J_comp]
  rw [l, r, ← F.J_comp_comp, F.act_natural_assoc, F.J_comp]

/-- Both native centrality squares hold against arbitrary computations. -/
theorem pure_central (f : A ⟶ B) : PremonoidalCategory.IsCentral ((includePure F).map f) := by
  constructor
  · intro X Y g
    change F.comp (actRight F (F.J f) X.val) (F.act B g) =
      F.comp (F.act A g) (actRight F (F.J f) Y.val)
    rw [actRight_J, actRight_J, F.act_natural]
  · intro X Y g
    change F.comp (actRight F g A) (F.act Y.val (F.J f)) =
      F.comp (F.act X.val (F.J f)) (actRight F g B)
    rw [F.act_J, F.act_J, actRight_natural]

omit [SymmetricCategory V] in
private theorem nested (X Y : V) (f : F.Hom A B) :
    F.act X (F.act Y f) =
      F.comp (F.J (α_ X Y A).inv) (F.comp (F.act (X ⊗ Y) f) (F.J (α_ X Y B).hom)) := by
  rw [F.act_assoc, F.J_comp_comp, Iso.inv_hom_id, F.id_comp]

omit [SymmetricCategory V] in
private theorem change_context {X Y : V} (p : X ⟶ Y) (f : F.Hom A B)
    {l : C ⟶ X ⊗ A} {r : X ⊗ B ⟶ D} {l' : C ⟶ Y ⊗ A} {r' : Y ⊗ B ⟶ D}
    (hl : l ≫ p ▷ A = l') (hr : p ▷ B ≫ r' = r) :
    F.comp (F.J l) (F.comp (F.act X f) (F.J r)) =
      F.comp (F.J l') (F.comp (F.act Y f) (F.J r')) := by
  rw [← hl, ← hr, ← F.J_comp_comp, F.act_natural_assoc, F.J_comp]

theorem assoc_left (f : F.Hom A B) (X Y : V) :
    F.comp (actRight F (actRight F f X) Y) (F.J (α_ B X Y).hom) =
      F.comp (F.J (α_ A X Y).hom) (actRight F f (X ⊗ Y)) := by
  simp only [actRight, F.act_comp, F.act_J, nested, F.assoc, F.J_comp_comp, ← F.J_comp]
  apply change_context F (braiding Y X).hom f <;> ext <;> simp

theorem assoc_middle (X : V) (f : F.Hom A B) (Y : V) :
    F.comp (actRight F (F.act X f) Y) (F.J (α_ X B Y).hom) =
      F.comp (F.J (α_ X A Y).hom) (F.act X (actRight F f Y)) := by
  simp only [actRight, F.act_comp, F.act_J, nested, F.assoc, F.J_comp_comp, ← F.J_comp]
  apply change_context F (braiding Y X).hom f <;> ext <;> simp

theorem unit_right (f : F.Hom A B) :
    F.comp (actRight F f (𝟙_ V)) (F.J (ρ_ B).hom) = F.comp (F.J (ρ_ A).hom) f := by
  have l : (braiding A (𝟙_ V)).hom ≫ (λ_ A).hom = (ρ_ A).hom := by simp
  have r : (braiding (𝟙_ V) B).hom ≫ (ρ_ B).hom = (λ_ B).hom := by simp
  simp only [actRight, F.assoc, ← F.J_comp, r, F.act_unit, F.J_comp_comp, l]

theorem pentagon (W X Y Z : V) :
    F.comp (actRight F (F.J (α_ W X Y).hom) Z)
      (F.comp (F.J (α_ W (X ⊗ Y) Z).hom) (F.act W (F.J (α_ X Y Z).hom))) =
    F.comp (F.J (α_ (W ⊗ X) Y Z).hom) (F.J (α_ W X (Y ⊗ Z)).hom) := by
  rw [actRight_J, F.act_J, ← F.J_comp, ← F.J_comp, ← F.J_comp, MonoidalCategory.pentagon]

theorem triangle (X Y : V) :
    F.comp (F.J (α_ X (𝟙_ V) Y).hom) (F.act X (F.J (λ_ Y).hom)) =
      actRight F (F.J (ρ_ X).hom) Y := by
  rw [actRight_J, F.act_J, ← F.J_comp, MonoidalCategory.triangle]

theorem braid_left (f : F.Hom A B) (X : V) :
    F.comp (actRight F f X) (F.J (braiding B X).hom) =
      F.comp (F.J (braiding A X).hom) (F.act X f) := by
  simp [actRight, F.assoc, ← F.J_comp, F.comp_id]

theorem braid_right (X : V) (f : F.Hom A B) :
    F.comp (F.act X f) (F.J (braiding X B).hom) =
      F.comp (F.J (braiding X A).hom) (actRight F f X) := by
  simp [actRight, F.J_comp_comp, F.id_comp]

theorem hexagon_forward (X Y Z : V) :
    F.comp (F.J (α_ X Y Z).hom) (F.comp (F.J (braiding X (Y ⊗ Z)).hom) (F.J (α_ Y Z X).hom)) =
      F.comp (actRight F (F.J (braiding X Y).hom) Z)
        (F.comp (F.J (α_ Y X Z).hom) (F.act Y (F.J (braiding X Z).hom))) := by
  simp only [actRight_J, F.act_J, ← F.J_comp, BraidedCategory.hexagon_forward]

theorem hexagon_reverse (X Y Z : V) :
    F.comp (F.J (α_ X Y Z).inv) (F.comp (F.J (braiding (X ⊗ Y) Z).hom) (F.J (α_ Z X Y).inv)) =
      F.comp (F.act X (F.J (braiding Y Z).hom))
        (F.comp (F.J (α_ X Z Y).inv) (actRight F (F.J (braiding X Z).hom) Y)) := by
  simp only [actRight_J, F.act_J, ← F.J_comp, BraidedCategory.hexagon_reverse]

end SSA.SequentialFoundations.Proofs
