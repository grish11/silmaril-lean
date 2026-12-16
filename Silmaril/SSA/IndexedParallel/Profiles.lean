module

public import Silmaril.SSA.IndexedParallel.Institution
public import Silmaril.SSA.IndexedLambdaSSA.Institution.Signatures

/-! # Products and coproducts in primitive signatures for parallel programs -/

@[expose] public section

namespace Silmaril.SSA.IndexedParallel.Profiles

open CategoryTheory Silmaril.Isotope
open Silmaril.Isotope.Institution (InstrSig)
open LetIter.ProofRelevant.Semantics
open IndexedProducts (Profile)
open IndexedLambdaSSA.Signatures (Sign equivalence reindex reindexIso)

universe u v w

variable (ν : Type w) [DecidableEq ν] (p : Profile)
  {α ε : Type u} [Subtyping (Ty α)] [TypeModel.{u,v} (Ty α)] [Bot ε]

/-- Signature endpoints retain their spelling. Arrows preserve their binary
expansions and exact effects. Judgments use the expanded types. -/
abbrev presented :=
  reindex p (institution (τ := Ty α) (ε := ε) ν p)

def forward : presented ν p ≅ (equivalence p α ε).functor ⋙ LetParIter.Institution.inst ν :=
  reindexIso p (toNative ν p)

def backward : LetParIter.Institution.inst ν ≅ (equivalence p α ε).inverse ⋙ presented ν p :=
  IndexedProducts.reverseIso (equivalence p α ε) (forward ν p)

/-- The composite corridor returns along the signature unit, including on model arrows. -/
theorem roundTrip (X : Sign p α ε) :
    (forward ν p).hom.app X ≫ (backward ν p).hom.app ((equivalence p α ε).functor.obj X) =
      (presented ν p).map ((equivalence p α ε).unit.app X) :=
  IndexedProducts.forward_reverse _ _ X

theorem nativeRoundTrip (Y : InstrSig (Ty α) ε) :
    (backward ν p).hom.app Y ≫ (forward ν p).hom.app ((equivalence p α ε).inverse.obj Y) =
      (LetParIter.Institution.inst ν).map ((equivalence p α ε).counitInv.app Y) :=
  IndexedProducts.reverse_forward _ _ Y

/-- Translate both type and parallel-node spellings between any two profiles. -/
def between (q : Profile) :
    presented ν p ≅ ((equivalence p α ε).trans (equivalence q α ε).symm).functor ⋙ presented ν q :=
  IndexedLambdaSSA.Signatures.compare p q (compare ν p q)

end Silmaril.SSA.IndexedParallel.Profiles
