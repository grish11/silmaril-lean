module

public import Silmaril.SSA.SequentialFoundations.Coproducts.Thms

/-!
# Changing the chosen feedback coproduct

New Silmaril comparison for Neel Krishnaswami, *ssa-v2*, notes/proofs.md
§§1.3–1.6. See NOTICES/KrishnaswamiSSA.
-/

@[expose] public section

namespace SSA.SequentialFoundations

open CategoryTheory MonoidalCategory Limits

universe u v w
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  (E : ElgotFreyd.{w} V)

local notation "C" => Computation E.toFreyd

abbrev chosen (X Y : C) : C := ⟨X.val ⊕ₒ Y.val⟩

noncomputable abbrev changeSum (X Y : C) : chosen E X Y ≅ X ⨿ Y :=
  sumIso E.toFreyd X.val Y.val

/-- Original dagger, with the return summand on the left. -/
def dagger {X Y : C} (f : X ⟶ chosen E Y X) : X ⟶ Y :=
  E.dagger f

/-- Convert only the output of the body before applying the source dagger. -/
@[instance_reducible] noncomputable def nativeIteration : Iteration C where
  iterate {X Y} f := dagger E (f ≫ (changeSum E Y X).inv)

end SSA.SequentialFoundations
