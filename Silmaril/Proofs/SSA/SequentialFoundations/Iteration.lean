module

public import Silmaril.SSA.SequentialFoundations.Iteration.Defs

/-! # Strong Elgot iteration in the native presentation of Krishnaswami's Freyd action -/

@[expose] public section

namespace SSA.SequentialFoundations.Proofs

open CategoryTheory MonoidalCategory Limits

universe u v w
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  (E : ElgotFreyd.{w} V)

local notation "C" => Computation E.toFreyd
local notation "J" => includePure E.toFreyd

variable {X Y Z : Computation E.toFreyd}

attribute [local instance] nativeIteration
private def l (X Y : C) : X ⟶ chosen E X Y := E.J (Distributive.inl X.val Y.val)
private def r (X Y : C) : Y ⟶ chosen E X Y := E.J (Distributive.inr X.val Y.val)
private def merge (f : X ⟶ Z) (g : Y ⟶ Z) : chosen E X Y ⟶ Z := E.copair f g

@[reassoc (attr := simp)]
private theorem l_merge (f : X ⟶ Z) (g : Y ⟶ Z) : l E X Y ≫ merge E f g = f :=
  E.inl_copair f g

@[reassoc (attr := simp)]
private theorem r_merge (f : X ⟶ Z) (g : Y ⟶ Z) : r E X Y ≫ merge E f g = g :=
  E.inr_copair f g

@[reassoc (attr := simp)]
private theorem inl_inv (X Y : C) : coprod.inl ≫ (changeSum E X Y).inv = l E X Y :=
  (Iso.comp_inv_eq (changeSum E X Y)).mpr (sumIso_inl E.toFreyd X.val Y.val).symm

@[reassoc (attr := simp)]
private theorem inr_inv (X Y : C) : coprod.inr ≫ (changeSum E X Y).inv = r E X Y :=
  (Iso.comp_inv_eq (changeSum E X Y)).mpr (sumIso_inr E.toFreyd X.val Y.val).symm

private theorem inv_merge (f : X ⟶ Z) (g : Y ⟶ Z) :
    (changeSum E X Y).inv ≫ merge E f g = coprod.desc f g := by
  apply coprod.hom_ext <;> simp

private theorem dagger_fix (f : X ⟶ chosen E Y X) :
    dagger E f = f ≫ merge E (𝟙 Y) (dagger E f) := E.fixpoint f

private theorem dagger_nat (f : X ⟶ chosen E Y X) (g : Y ⟶ Z) :
    dagger E f ≫ g = dagger E (f ≫ merge E (g ≫ l E Z X) (r E Z X)) :=
  E.naturality f g

private theorem merge_J {A B D : V} (f : A ⟶ D) (g : B ⟶ D) :
    merge E ((J).map f) ((J).map g) = (J).map (Distributive.desc f g) := by
  change E.copair (E.J f) (E.J g) = E.J _
  apply E.copair_ext
  · rw [E.inl_copair, ← E.J_comp, Distributive.inl_desc]
  · rw [E.inr_copair, ← E.J_comp, Distributive.inr_desc]

private theorem dagger_codiag (f : X ⟶ chosen E (chosen E Y X) X) :
    dagger E (dagger E f) = dagger E (f ≫ merge E (𝟙 _) (r E Y X)) := by
  have h : merge E (𝟙 _) (r E Y X) = (J).map (Distributive.desc
      (𝟙 (Y.val ⊕ₒ X.val)) (Distributive.inr Y.val X.val)) := merge_J E _ _
  rw [h]
  exact (E.codiagonal f).symm

theorem iterate_chosen (f : X ⟶ chosen E Y X) :
    iterate (f ≫ (changeSum E Y X).hom) = dagger E f := by
  change dagger E ((f ≫ (changeSum E Y X).hom) ≫ (changeSum E Y X).inv) = _
  simp

theorem nativeElgot : ElgotCategory C := by
  constructor
  · intro X Y f
    change dagger E (f ≫ (changeSum E Y X).inv) = _
    rw [dagger_fix, Category.assoc, inv_merge]
    rfl
  · intro X Y Z f g
    change dagger E (f ≫ (changeSum E Y X).inv) ≫ g =
      dagger E ((f ≫ coprod.map g (𝟙 X)) ≫ (changeSum E Z X).inv)
    rw [dagger_nat, Category.assoc, Category.assoc, inv_merge]
    congr 2
    apply coprod.hom_ext <;> simp
  · intro X Y f
    change dagger E (dagger E (f ≫ (changeSum E (Y ⨿ X) X).inv) ≫ (changeSum E Y X).inv) =
      dagger E ((f ≫ coprod.desc (𝟙 _) coprod.inr) ≫ (changeSum E Y X).inv)
    rw [dagger_nat, dagger_codiag]
    simp only [Category.assoc]
    congr 2
    apply coprod.hom_ext <;> simp

private theorem state_change {A D : V} (h : A ⟶ D) (B : C) :
    coprod.map (𝟙 B) ((J).map h) ≫ (changeSum E B ((J).obj D)).inv =
      (changeSum E B ((J).obj A)).inv ≫
        (J).map (Distributive.desc (Distributive.inl B.val D) (h ≫ Distributive.inr B.val D)) := by
  rw [← merge_J, inv_merge]
  apply coprod.hom_ext
  · simp [l]; rfl
  · simp [r]; rfl

theorem native_uniform {A D : V} {B : C}
    (f : (J).obj A ⟶ B ⨿ (J).obj A) (g : (J).obj D ⟶ B ⨿ (J).obj D) (h : A ⟶ D)
    (comm : f ≫ coprod.map (𝟙 B) ((J).map h) = (J).map h ≫ g) :
    iterate f = (J).map h ≫ iterate g := by
  let f' := f ≫ (changeSum E B ((J).obj A)).inv
  let g' := g ≫ (changeSum E B ((J).obj D)).inv
  have eqn : f' ≫ (J).map
      (Distributive.desc (Distributive.inl B.val D) (h ≫ Distributive.inr B.val D)) =
      (J).map h ≫ g' := by
    dsimp only [f', g']
    rw [Category.assoc, ← state_change, ← Category.assoc, comm, Category.assoc]
  exact E.uniformity f' g' h eqn

variable [SymmetricCategory V]

private def dist (Z Y X : C) : Z ⊗ chosen E Y X ⟶ chosen E (Z ⊗ Y) (Z ⊗ X) :=
  E.J (Distributive.distl Z.val Y.val X.val)

private theorem l_dist (Z Y X : C) :
    Z ◁ l E Y X ≫ dist E Z Y X = l E (Z ⊗ Y) (Z ⊗ X) := by
  change E.comp (E.act Z.val (E.J (Distributive.inl Y.val X.val))) (E.J _) = E.J _
  rw [E.act_J, ← E.J_comp, Distributive.whiskerLeft_inl_distl]
  rfl

private theorem r_dist (Z Y X : C) :
    Z ◁ r E Y X ≫ dist E Z Y X = r E (Z ⊗ Y) (Z ⊗ X) := by
  change E.comp (E.act Z.val (E.J (Distributive.inr Y.val X.val))) (E.J _) = E.J _
  rw [E.act_J, ← E.J_comp, Distributive.whiskerLeft_inr_distl]
  rfl

private theorem distributor (Z Y X : C) :
    DistributivePremonoidalCategory.leftInv Z Y X ≫ (changeSum E (Z ⊗ Y) (Z ⊗ X)).inv =
      Z ◁ (changeSum E Y X).inv ≫ dist E Z Y X := by
  apply (Iso.inv_comp_eq (DistributiveTensor.leftIso Z Y X)).mpr
  change _ = DistributiveTensor.leftHom Z Y X ≫ _
  apply coprod.hom_ext
  · rw [inl_inv, DistributiveTensor.inl_leftHom_assoc, ← PremonoidalCategory.whiskerLeft_comp_assoc,
      inl_inv, l_dist]
  · rw [inr_inv, DistributiveTensor.inr_leftHom_assoc, ← PremonoidalCategory.whiskerLeft_comp_assoc,
      inr_inv, r_dist]

theorem native_strength (Z : C) (f : X ⟶ Y ⨿ X) :
    iterate ((Z ◁ f) ≫ DistributivePremonoidalCategory.leftInv Z Y X) = Z ◁ iterate f := by
  change dagger E (((Z ◁ f) ≫ _) ≫ (changeSum E (Z ⊗ Y) (Z ⊗ X)).inv) = _
  rw [Category.assoc, distributor, ← PremonoidalCategory.whiskerLeft_comp_assoc]
  exact (E.strength Z.val (f ≫ (changeSum E Y X).inv)).symm

end SSA.SequentialFoundations.Proofs
