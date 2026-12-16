module

public import Silmaril.SSA.HigherEEC.Resource

public section

namespace Silmaril.Proofs.SSA.HigherEEC.Resource

open CategoryTheory Limits
open _root_.SSA.Nom (Nominal)
open Silmaril.SSA.HeapSlice (Family Hom)
open Silmaril.SSA.HigherEEC.Structural

variable {A W : Type} [Nominal A W] (X : Family A W) (T : CategoryTheory.Monad (Family A W))
  [HasCoequalizers T.Algebra] {B C : Type}

theorem pointArrow_unit (i : B) :
    pointArrow X T B (Sigma.ι (fun _ : B => T.free.obj X) i) =
      (slot X i).comp (T.η.app (bundle X B)) := by
  change T.adj.homEquiv _ _ (_ ≫ (freeCopies X T B).hom) = _
  rw [freeCopies_slot, Adjunction.homEquiv_unit, Monad.adj_unit]
  exact (T.η.naturality (slot X i)).symm

private theorem remap (g : B → (T.free.obj X ⟶ copies X T C)) :
    Sigma.desc g ≫ (freeCopies X T C).hom =
      (freeCopies X T B).hom ≫ (T.adj.homEquiv (bundle X B) (T.free.obj (bundle X C))).symm
        (assemble X (fun i => pointArrow X T C (g i))) := by
  apply Sigma.hom_ext
  intro i
  rw [← Category.assoc, Sigma.ι_comp_desc, ← Category.assoc, freeCopies_slot]
  apply (T.adj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply]
  rfl

theorem pointArrow_bind (f : T.free.obj X ⟶ copies X T B) (g : B → (T.free.obj X ⟶ copies X T C)) :
    pointArrow X T C (f ≫ Sigma.desc g) =
      pointArrow X T B f ≫ T.map (assemble X (fun i => pointArrow X T C (g i))) ≫ T.μ.app _ := by
  change T.adj.homEquiv _ _ ((f ≫ Sigma.desc g) ≫ (freeCopies X T C).hom) = _
  rw [Category.assoc, remap, ← Category.assoc, Adjunction.homEquiv_naturality_right,
    Adjunction.homEquiv_counit, Monad.adj_counit]
  rfl

end Silmaril.Proofs.SSA.HigherEEC.Resource
