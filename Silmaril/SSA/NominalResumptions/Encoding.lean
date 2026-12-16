module

public import Silmaril.SSA.NominalResumptions.Defs
public import Mathlib.CategoryTheory.Endofunctor.Algebra

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits

open ResumptionModel

variable {A : Type} [DecidableEq A] [Infinite A]

/-- A natural, injective observation of one layer in a small family of tests.
Positions, dead observations and bounds may vary by test. Equivariance is
enforced on the whole orbit of each source state in the finality proof. -/
structure Encoding (Fml X : NomSet A) (T : NomSet A ⥤ NomSet A) where
  tests : Profile A
  read {Y : NomSet A} : T.obj Y → View tests Fml X Y
  injective {Y} : Function.Injective (read (Y := Y))
  natural {Y Z} (f : Y ⟶ Z) (y : T.obj Y) : read (T.map f y) = (read y).map (arrow f)
  bound {Y} (y : T.obj Y) (i : tests.I) : Bounded (tests.K i) (read y i).ex

end Silmaril.SSA.NominalResumptions
