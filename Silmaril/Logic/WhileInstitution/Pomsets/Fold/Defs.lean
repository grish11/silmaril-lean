module

public import Silmaril.Logic.WhileInstitution.Pomsets.Defs
public import Silmaril.Semantics.Pomset.While.Shared.Defs

/-! # Pomset models of the shared sequential and parallel WHILE syntax -/

@[expose] public section

namespace Silmaril.Logic.WhileInstitution.Pomsets

open Semantics
open While.Syntax (Cmd PCmd)
open Pomset.While.Shared (sequential parallel)

universe e

variable {A G L : Type*} (skip : Set (Pomset.{e} L))
  (atom : A → Set (Pomset.{e} L)) (guard : G → Bool → Set (Pomset.{e} L))

/-- The sequential model closes the outcomes of the complete fold under isomorphism. -/
def seqModel : Cmd A G → Set (Pomset.{e} L) :=
  observe (sequential skip atom guard)

/-- The parallel model uses the same observations and allows forks at any depth. -/
def parModel : PCmd A G → Set (Pomset.{e} L) :=
  observe (parallel skip atom guard)

end Silmaril.Logic.WhileInstitution.Pomsets
