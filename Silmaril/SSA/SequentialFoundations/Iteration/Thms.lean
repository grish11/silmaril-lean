module

public import Silmaril.SSA.SequentialFoundations.Iteration.Defs
import Silmaril.Proofs.SSA.SequentialFoundations.Iteration

/-! # Strong Elgot iteration in the native presentation of Krishnaswami's Freyd action -/

@[expose] public section

namespace SSA.SequentialFoundations

open CategoryTheory MonoidalCategory Limits

universe u v w
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  (E : ElgotFreyd.{w} V)

local notation "C" => Computation E.toFreyd
local notation "J" => includePure E.toFreyd

variable {X Y Z : Computation E.toFreyd}

attribute [local instance] nativeIteration

theorem iterate_chosen (f : X ⟶ chosen E Y X) :
    iterate (f ≫ (changeSum E Y X).hom) = dagger E f :=
  Proofs.iterate_chosen E f

theorem nativeElgot : ElgotCategory C :=
  Proofs.nativeElgot E

variable [SymmetricCategory V]

attribute [local instance] nativeElgot

/-- All five laws hold for the globally selected feedback sums. Install
`nativeIteration E` and `nativeElgot E` locally to use this structure. -/
@[instance_reducible] noncomputable def nativeStrong
    [HasFiniteCoproducts V] [DistributiveTensor V] : StrongElgotFreydCategory J where
  toDistributiveFreydCategory := inferInstance
  uniformity := by exact Proofs.native_uniform E
  iterate_whiskerLeft := by exact Proofs.native_strength E

end SSA.SequentialFoundations
