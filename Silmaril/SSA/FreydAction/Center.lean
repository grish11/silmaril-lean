module

public import Silmaril.SSA.FreydAction.RoundTrip

import Silmaril.Proofs.SSA.FreydAction.Center

/-! # The comparison preserves each evaluation order and detects central computations -/

@[expose] public section

namespace SSA.FreydAction

open CategoryTheory PremonoidalCategory
open scoped MonoidalCategory

universe u v s w t
variable {V : Type u} {C : Type s} [Category.{v} V] [Category.{w} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  {J : V ⥤ C} [FreydCategory J] {A B D : V}

open SequentialFoundations (Computation)

namespace Representation

variable [Distributive V] {F : Freyd.{t} V} (E : Representation J F)
  {X Y Z W : Computation F}

theorem leftTensor_map (f : X ⟶ Y) (g : Z ⟶ W) :
    leftTensor (E.functor.map f) (E.functor.map g) ≫ (E.tensorIso Y W).hom =
      (E.tensorIso X Z).hom ≫ E.functor.map (leftTensor f g) :=
  Proofs.leftTensor_map E f g

theorem rightTensor_map (f : X ⟶ Y) (g : Z ⟶ W) :
    rightTensor (E.functor.map f) (E.functor.map g) ≫ (E.tensorIso Y W).hom =
      (E.tensorIso X Z).hom ≫ E.functor.map (rightTensor f g) :=
  Proofs.rightTensor_map E f g

theorem exchange_iff (f : X ⟶ Y) (g : Z ⟶ W) :
    leftTensor (E.functor.map f) (E.functor.map g) = rightTensor (E.functor.map f) (E.functor.map g) ↔
      leftTensor f g = rightTensor f g :=
  Proofs.exchange_iff E f g

theorem central_iff (f : X ⟶ Y) : IsCentral (E.functor.map f) ↔ IsCentral f :=
  Proofs.central_iff E f

end Representation
end SSA.FreydAction
