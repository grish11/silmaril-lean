module

public import Silmaril.SSA.IndexedParallel.Institution
public import Silmaril.SSA.IndexedProducts.Signatures

/-! # Changing primitive signatures for parallel programs

For simple types take `E := IndexedLambdaSSA.Signatures.equivalence p α ε`.
This version also works for any other presentation of the native signatures.
-/

@[expose] public section

namespace Silmaril.SSA.IndexedParallel.Profiles

open CategoryTheory Silmaril.Isotope
open Silmaril.Isotope.Institution (InstrSig)
open LetIter.ProofRelevant.Semantics
open IndexedProducts (Profile)

universe u v w

variable (ν : Type w) [DecidableEq ν] (p : Profile)
  {τ ε : Type u} [TypeFormers τ] [Subtyping τ] [TypeModel.{u,v} τ] [Bot ε]
  {S T : Type*} [Category* S] [Category* T] (E : S ≌ InstrSig τ ε)

/-- Term judgments use the expanded signature. The source retains its own objects and maps. -/
abbrev presented := E.functor ⋙ institution ν p

def forward : presented ν p E ≅ E.functor ⋙ LetParIter.Institution.inst ν :=
  Functor.isoWhiskerLeft E.functor (toNative ν p)

def backward : LetParIter.Institution.inst ν ≅ E.inverse ⋙ presented ν p E :=
  IndexedProducts.reverseIso E (forward ν p E)

/-- The composite corridor returns along the signature unit, including on model arrows. -/
theorem roundTrip (X : S) :
    (forward ν p E).hom.app X ≫ (backward ν p E).hom.app (E.functor.obj X) =
      (presented ν p E).map (E.unit.app X) :=
  IndexedProducts.forward_reverse E _ X

theorem nativeRoundTrip (Y : InstrSig τ ε) :
    (backward ν p E).hom.app Y ≫ (forward ν p E).hom.app (E.inverse.obj Y) =
      (LetParIter.Institution.inst ν).map (E.counitInv.app Y) :=
  IndexedProducts.reverse_forward E _ Y

/-- Use different profile and signature presentations on the two sides. -/
def between (q : Profile) (D : T ≌ InstrSig τ ε) :
    presented ν p E ≅ (E.trans D.symm).functor ⋙ presented ν q D :=
  forward ν p E ≪≫ Functor.isoWhiskerLeft E.functor (backward ν q D)

end Silmaril.SSA.IndexedParallel.Profiles
