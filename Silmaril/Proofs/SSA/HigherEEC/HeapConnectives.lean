module

public import Silmaril.SSA.HigherEEC.HeapConnectives

public section

namespace Silmaril.Proofs.SSA.HigherEEC.HeapConnectives

open CategoryTheory Limits
open _root_.SSA (NomSepAlg)
open Silmaril.SSA
open Silmaril.SSA.HeapSlice (Family Hom)
open Silmaril.SSA.HeapLocal (Store)
open Silmaril.SSA.HeapLocal.Algebra
open Silmaril.SSA.HigherEEC.Structural

variable {A H B : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H]
  {b : Bool} (P Q : Alg A H b)

theorem section_pick (f : B → (P ⟶ Q)) (i : B) :
    (pick i).comp (linearSections P Q B f) = linearPoint P Q (f i) := by
  let k : tensorAlg (values A H b B) P ⟶ Q := (indexed B P Q).symm f
  have hk : both (literal i) (𝟙 P) ≫ k = (leftUnit P).hom ≫ f i := by
    apply (cancel_epi (leftUnit P).inv).mp
    rw [Iso.inv_hom_id_assoc, ← Category.assoc]
    exact congrFun ((indexed B P Q).apply_symm_apply f) i
  change pick i ≫ (adjunction A H b).homEquiv _ _ (closedEquiv (values A H b B) P Q k) = _
  rw [← Adjunction.homEquiv_naturality_left]
  change (adjunction A H b).homEquiv _ _ (literal i ≫ closedEquiv (values A H b B) P Q k) = _
  rw [← closed_natural, hk]
  rfl

theorem return_pick (X : Family A H) (b : Bool) (i : B) :
    inject (Free b X) i ≫ (dataReturn b B X).hom = freeMap b (slot X i) := by
  apply (cancel_epi (leftUnit (Free b X)).hom).mp
  change (leftUnit (Free b X)).hom ≫
    ((leftUnit (Free b X)).inv ≫ both (freeMap b (pick i)) (𝟙 (Free b X))) ≫
      (joinFree b (discrete B) X ≫ freeMap b (bundleIso B X).hom) = _
  rw [Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, joinFree_left, joinFree_leftUnit, both_id]
  simp only [Category.id_comp, Category.assoc, freeMap, ← Functor.map_comp]
  rfl

end Silmaril.Proofs.SSA.HigherEEC.HeapConnectives
