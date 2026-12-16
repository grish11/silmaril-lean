module

public import Silmaril.SSA.ResumptionModel.Trees.Thms
import Silmaril.Proofs.SSA.ResumptionModel.Free

/-! # Freeness of Neel Krishnaswami's tree monad, including its original iteration (M1) -/

public section

namespace Silmaril.SSA.ResumptionModel

open CategoryTheory Calco2019

universe u
variable {Act : Type u} {R : Act → Type u} {X Y : Type u}

/-- In particular, the chosen solution of an infinite sequence of silent calls is bottom. -/
theorem iterate_eq (f : X → SSA.Tree R (Y ⊕ X))
    (hf : (family R).ResumptionGuard (trees R) (Y := Y) (Z := X) (TypeCat.ofHom f)) (x : X) :
    (family R).iterateResumption (trees R) (TypeCat.ofHom f) hf x = SSA.Tree.dagger f x :=
  Proofs.iterate_eq f hf x

/-- No guard assumption is required in the complete Elgot monad. -/
theorem dagger_eq (f : X → SSA.Tree R (Y ⊕ X)) (x : X) :
    ((free R).obj.iteration.iterate (Y := Kleisli.mk _ Y)
      (kleisliArrow (TypeCat.ofHom f)) ((free R).property _)).of x = SSA.Tree.dagger f x :=
  iterate_eq f _ x

/-- Any assignment of a meaning to each action instance extends uniquely. -/
theorem freeInstances (S : Maybe.TotalElgot (typeCoproducts : Coproducts (Type u)))
    (g : ∀ a : Act, S.obj.monad.obj (R a)) :
    ∃! k : free R ⟶ S, ∀ a : Act,
      k.hom.hom.app (R a) (SSA.Tree.node a SSA.Tree.ret) = g a :=
  Proofs.freeInstances S g

end Silmaril.SSA.ResumptionModel
