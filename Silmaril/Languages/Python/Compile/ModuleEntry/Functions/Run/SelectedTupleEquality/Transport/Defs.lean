module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality.Defs

/-! # Feed the reached continuation into module completion and handlers

The ordinary module instruction stream does not call this adapter. It
transports a reached standalone observation, not authorization to start a
call or to finish a still-running invocation. -/

@[expose] public section

namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality.Transport

open Core.Module.Functions (Session reachedSession)

/-- Use the reached write overlay, including when the call stopped before a
Python completion. A fuel cutoff has no module completion at all. -/
def project (session : Session) (observed : Observation) : Session × Option Completion :=
  (reachedSession session.globals observed.heap session.lists session.classBuilder,
  match observed.completion with
  | .ok () => some .normal
  | .error (.raised error) => some (.raised error)
  | .error (.executorFault fault) => some (.executorFault fault)
  | .error (.publicationFault fault) => some (.codeFault fault)
  | .error .unsupported => some .scalarProfile
  | .error .cutoff => none)

/-- Deliver a terminal observation at the end of the protected body to the
existing handler/cleanup state machine. A live cutoff does not select an arm
or execute cleanup. The projected reached session is still available. -/
def finishTry? {scope : Source.Scope} (session : Session) (observed : Observation) (phase : TryPhase scope) :
    Option (TryState scope) :=
  let (reached, completion) := project session observed
  completion.map fun pending => finishTrySuite reached pending phase

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality.Transport
