module

public import Silmaril.Logic.WhileInstitution.Effects.Defs
public import Silmaril.Semantics.Pomset.Defs

/-! # Shared access observations of labelled pomsets -/

@[expose] public section

namespace Silmaril.Logic.WhileInstitution.Effects.Pomsets

open Silmaril.Semantics

/-- A label decoder supplies all three fields or omits the occurrence. -/
structure Access (T R : Type) where
  thread : T
  resource : R
  kind : Kind

variable {L : Type*} {T R : Type} (decode : L → Option (Access T R))

/-- The graph of successful decoding. Repeated labels retain separate occurrences. -/
structure Occurrence (P : Pomset.{0} L) where
  event : P.E
  access : Access T R
  decoded : decode (P.label event) = some access

/-- Restrict the original transitive order to decoded events. -/
def execution (P : Pomset.{0} L) : Execution T R where
  Event := Occurrence decode P
  thread e := e.access.thread
  resource e := e.access.resource
  kind e := e.access.kind
  before e d := P.lt e.event d.event
  irrefl e := P.lt_irrefl e.event
  trans := P.lt_trans

end Silmaril.Logic.WhileInstitution.Effects.Pomsets
