module

public import Silmaril.SSA.NominalResumptions.Sums
import Silmaril.Proofs.SSA.NominalResumptions.Extensive

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits

open Calco2019
variable (A : Type) [DecidableEq A]

/-- Nominal sets have disjoint universal countable coproducts and
countable disjoint unions of complemented subobjects. -/
theorem hyperextensive : Maybe.Hyperextensive (NomSet A) :=
  Proofs.hyperextensive

attribute [local instance] hyperextensive

/-- Complete Elgot monads and their iteration-preserving morphisms. -/
abbrev Total := Maybe.TotalElgot (sums A)

/-- A concrete initial monad with one divergence. -/
noncomputable def partiality : Total A :=
  ⟨Maybe.hyperextensiveElgot (terminalOne A), Maybe.hyperextensiveElgot_total (terminalOne A)⟩

noncomputable def initialPartiality : IsInitial (partiality A) :=
  Maybe.hyperextensiveInitial (terminalOne A)

end Silmaril.SSA.NominalResumptions
