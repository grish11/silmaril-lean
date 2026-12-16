module

public import Silmaril.SSA.NominalResumptions.Encoding
public import Silmaril.SSA.NominalResumptions.Polynomial
import Silmaril.Proofs.SSA.NominalResumptions.Final

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits

open ResumptionModel

variable {A : Type} [DecidableEq A] [Infinite A] {Fml X : NomSet A}
  {T : NomSet A ⥤ NomSet A}

/-- Homomorphisms quantify over every nominal coalgebra in the small
universe, with the actual functor on both sides of the square. -/
theorem Encoding.hasTerminal (E : Encoding Fml X T) :
    HasTerminal (Endofunctor.Coalgebra T) :=
  Proofs.hasTerminal E

/-- An injective natural observation of a segment functor *before*
the resumption polynomial is substituted. -/
structure Display (T : NomSet A ⥤ NomSet A) where
  tests : Profile A
  read {Y : NomSet A} : T.obj Y → ∀ i, Seg.NObs A (tests.P i) (tests.L i) Y
  injective {Y} : Function.Injective (read (Y := Y))
  natural {Y Z} (f : Y ⟶ Z) (y : T.obj Y) (i : tests.I) :
    read (T.map f y) i = mapObs (arrow f) (read y i)
  bound {Y} (y : T.obj Y) (i : tests.I) : Bounded (tests.K i) (read y i).ex

/-- A natural subfunctor inherits the same observations and bounds. -/
def Display.pull (E : Display T) {S : NomSet A ⥤ NomSet A} (j : S ⟶ T)
    (inj : ∀ X, Function.Injective (j.app X)) : Display S where
  tests := E.tests
  read {X} x := E.read (j.app X x)
  injective {X} _ _ h := inj X (E.injective h)
  natural f x i := (congrArg (fun y => E.read y i)
    (HeapSlice.congr_apply (j.naturality f) x)).trans (E.natural f _ i)
  bound x i := E.bound (j.app _ x) i

def Display.encoding (E : Display T) (Fml X : NomSet A) : Encoding Fml X (heads Fml X ⋙ T) where
  tests := E.tests
  read {Y} := E.read (Y := (heads Fml X).obj Y)
  injective {Y} _ _ h := E.injective (Y := (heads Fml X).obj Y) h
  natural f y := funext (E.natural ((heads Fml X).map f) y)
  bound := E.bound

/-- Transport bounded observations along a natural isomorphism of layers. -/
def Encoding.ofIso (E : Encoding Fml X T) {S : NomSet A ⥤ NomSet A} (j : S ≅ T) :
    Encoding Fml X S where
  tests := E.tests
  read {Y} y := E.read (j.hom.app Y y)
  injective {Y} x y h := by
    have h' := congrArg (j.inv.app Y).toFun (E.injective h)
    simpa only [← HeapSlice.comp_apply, Iso.hom_inv_id_app, HeapSlice.id_apply] using h'
  natural f y := (congrArg E.read (HeapSlice.congr_apply (j.hom.naturality f) y)).trans (E.natural f _)
  bound y i := E.bound (j.hom.app _ y) i

end Silmaril.SSA.NominalResumptions
