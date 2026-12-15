module

public import Silmaril.Wasm.Execution.ForthFunctions.Models.Interpretation
public import Silmaril.Calculi.Forth.Institution.Specification.Defs

/-! # Observing a linked instance at startup or throughout its lifetime -/

@[expose] public section

namespace Silmaril.Wasm.Execution.ForthFunctions.Views

open Silmaril.Calculi Forth.Institution Models

variable {N H : Type}

abbrev IOResult (H : Type) := State H × Answer H

/-- Full input and reply of the existing finite system, indexed by linked modules.
This also includes inputs outside the store invariant. -/
def full : Observation (@alphabet N H) where
  Result _ := IOResult H
  behavior l := finite.behavior l.system

/-- Restrict the inputs without identifying any outcomes. -/
def onInputs (allowed : Linked N H → State H → Prop) : Observation (@alphabet N H) :=
  full.project (O := fun _ => IOResult H) (fun l io out => allowed l io.1 ∧ io = out)

/-- Reinsert the known world in a startup observation. -/
def embed (l : Linked N H) (io : List Core.Val × Answer H) : IOResult H :=
  (l.initial io.1, io.2)

def startup : Observation (@alphabet N H) :=
  onInputs (fun l st => st = l.initial st.stack)

/-- All valid extensions of the linked store, including mutable writes
and allocations. No unhandled failure is pending on entry. -/
def Live (l : Linked N H) (st : State H) : Prop :=
  Core.StoreOk st.world.store ∧ Core.Extend l.ready.store st.world.store ∧ st.world.failure = none

def live : Observation (@alphabet N H) := onInputs Live

/-- Unlike the unrestricted Forth stack observer, this starts at the linked world. -/
def startupStacks : Observation (@alphabet N H) :=
  (observe computed).project (O := fun _ => List Core.Val × Forth.Outcome Core.Val)
    (fun _ io out => (io.1, io.2.outcome) = out)

end Silmaril.Wasm.Execution.ForthFunctions.Views
