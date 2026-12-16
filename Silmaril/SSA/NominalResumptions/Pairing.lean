module

public import Silmaril.SSA.NominalResumptions.Names
public import Mathlib.CategoryTheory.Monad.Basic

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits

variable (A : Type) [DecidableEq A]

abbrev atoms := nominalSet A A
abbrev atomPairs := nominalSet A (A × A)

/-- Only the unit equation of cartesian strength at two copies of the
atom object. The putative pairing function need not even be equivariant. -/
def PairsAtoms (T : CategoryTheory.Monad (NomSet A)) : Prop :=
  ∃ st : A → T.obj (atoms A) → T.obj (atomPairs A),
    ∀ a b : A, st a (T.η.app (atoms A) b) = T.η.app (atomPairs A) (a, b)

end Silmaril.SSA.NominalResumptions
