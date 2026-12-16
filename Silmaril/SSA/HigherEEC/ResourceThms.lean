module

public import Silmaril.SSA.HigherEEC.Resource
public import Silmaril.SSA.HeapSlice.Parameters
import Silmaril.Proofs.SSA.HigherEEC.Resource

/-! # Structural parameters and resource computations -/

@[expose] public section

namespace Silmaril.SSA.HigherEEC.Structural

open CategoryTheory Limits
open _root_.SSA.Nom (Nominal)
open HeapSlice (Family Hom)

section Parameters

variable {A W : Type} [DecidableEq A] [_root_.SSA.NomSepAlg A W] (B : Type)

/-- Discrete external values own the empty resource. -/
def discrete : Family A W :=
  letI := Nominal.discrete A B
  (HeapSlice.laws A W).pure B

/-- External parameters are exactly the restriction of the separating tensor
to discrete, empty-footprint data in its first argument. -/
def bundleIso (X : Family A W) : HeapSlice.tensor (discrete B) X ≅ bundle X B :=
  letI := Nominal.discrete A B
  (HeapSlice.laws A W).pureTensor B X ≪≫
    { hom := ⟨fun p => ⟨p.1, p.2⟩, fun _ _ => rfl, fun _ => rfl⟩
      inv := ⟨fun t => (t.idx, t.val), fun _ _ => rfl, fun _ => rfl⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }

end Parameters

variable {A W : Type} [Nominal A W] (X : Family A W) (T : CategoryTheory.Monad (Family A W))
  [HasCoequalizers T.Algebra] {B C : Type}

/-- A pure return selects the tag and sends the resource through the unit. -/
theorem pointArrow_unit (i : B) :
    pointArrow X T B (Sigma.ι (fun _ : B => T.free.obj X) i) =
      (slot X i).comp (T.η.app (bundle X B)) :=
  Silmaril.Proofs.SSA.HigherEEC.Resource.pointArrow_unit X T i

/-- EEC sequencing is the original resource monad's Kleisli composition. -/
theorem pointArrow_bind (f : T.free.obj X ⟶ copies X T B) (g : B → (T.free.obj X ⟶ copies X T C)) :
    pointArrow X T C (f ≫ Sigma.desc g) =
      pointArrow X T B f ≫ T.map (assemble X (fun i => pointArrow X T C (g i))) ≫ T.μ.app _ :=
  Silmaril.Proofs.SSA.HigherEEC.Resource.pointArrow_bind X T f g

end Silmaril.SSA.HigherEEC.Structural
