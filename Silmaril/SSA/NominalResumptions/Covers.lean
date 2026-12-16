module

public import Silmaril.SSA.NominalResumptions.Defs
public import Mathlib.CategoryTheory.Endofunctor.Algebra

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits

open Endofunctor
variable {A : Type} (F : NomSet A ⥤ NomSet A)

/-- A small family of coalgebras from which every state of every
coalgebra is the image of a state under a coalgebra morphism. -/
structure CoalgebraCover where
  Index : Type
  model : Index → Coalgebra F
  covers (C : Coalgebra F) (x : C.V) :
    ∃ (i : Index) (f : model i ⟶ C) (y : (model i).V), f.f y = x

end Silmaril.SSA.NominalResumptions
