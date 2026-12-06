module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.Defs

/-! Standalone probes and the Seeded adapter for the shared selected call. -/

@[expose] public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality

open Core.Closure (Heap Value)
open Core.Closure.Executor (CodeTable)
open Core.Module.Functions (Session TopFunction)
open Core.Module.SeededCall (Namespace)
open Core.Module.TupleDispatch (Element)

/-- Standalone probes perform a publication themselves. Module dispatch uses
its own already-reached publication instead. -/
def runPublished (session : Session) (table : CodeTable) (fuel : Nat) (name : String) (function : TopFunction)
    (site : Site) : Observation :=
  match session.publish table name function with
  | .error failure => SelectionFailure session.heap (.publicationFault failure)
  | .ok reached =>
    match select (ordinaryLookup reached) table [function.closure] site with
    | .error failure => SelectionFailure reached.heap failure
    | .ok selected => runSelected reached table fuel selected

open Core.Closure.Finite (HeapTable)

def runSelectedFinite (session : Session) (rows : Core.Closure.Finite.Executor.CodeRows)
    (heap : HeapTable) (fuel : Nat) (selected : Selected) : Observation × Core.Closure.Finite.Executor.State :=
  let (events, reached) := Core.Closure.Finite.Executor.runPrefixWith rows session.globals session.classBuilder fuel
    (.running ⟨heap, callerFrame⟩ (callerBody selected) [])
  (settle selected session.globals events reached.project, reached)

def runPublishedFinite (session : Session) (rows : Core.Closure.Finite.Executor.CodeRows) (heap : HeapTable)
    (fuel : Nat) (name : String) (function : TopFunction) (site : Site) :
    Observation × Option Core.Closure.Finite.Executor.State :=
  let session := { session with heap := heap.project }
  match session.publish rows.project name function with
  | .error failure => (SelectionFailure session.heap (.publicationFault failure), none)
  | .ok reached =>
    match select (ordinaryLookup reached) rows.project [function.closure] site with
    | .error failure => (SelectionFailure reached.heap failure, none)
    | .ok selected =>
      let (observed, finite) := runSelectedFinite reached rows heap fuel selected
      (observed, some finite)

/-- Missing and unprojectable are different, and a selected shadow never
falls back to the explicit builtin entry. -/
def seededLookup (space : Namespace) (name : String) : Except Stop Value :=
  match space.lookupGlobal name with
  | none => .error (.raised (.nameError name))
  | some value => (Seeded.ordinaryValue? value).elim (.error .unsupported) .ok

def HelperObservation.seededResult (observed : HelperObservation) : Core.Module.SeededCall.Result :=
  match observed.comparison with
  | .equal => .ok .none
  | .unequal left right => .error (.raised (.assertionError (.tuplePair (left.map Element.int) (right.map Element.int))))

def Stop.seededFailure (space : Namespace) (heap : Heap) : Stop → Seeded.ModuleFailure
  | .raised error => .ofCall (Seeded.callbackError (Seeded.applyGlobalWrites space heap) error)
  | .unsupported => .unsupported
  | .publicationFault error => .publicationFault error
  | .executorFault fault => .directCallFault fault
  | .cutoff => .directCallFuelExhausted

def settleSeeded (space : Namespace) (site : Site) (observed : Observation) : Seeded.Effect × Heap :=
  let inner := observed.inner.toList.map fun result =>
    (⟨site.inner, ⟨(result.map Seeded.seededValue).mapError
      (Seeded.callbackError (Seeded.applyGlobalWrites space observed.heap)), none⟩⟩ : Seeded.CallEvent)
  -- Preserve the terminal Python instance for handler delivery, while the
  -- helper receipt still records the observed legacy tuple-pair result.
  let binding := (observed.completion.map fun _ => none).mapError (Stop.seededFailure space observed.heap)
  let effect : Seeded.Effect := match observed.helper with
    | some helper =>
      let settled := Seeded.acceptObservation .discard site.outer ⟨helper.seededResult, none⟩ observed.heap
      { settled with binding, calls := inner ++ settled.calls }
    | none => ⟨binding, inner, none⟩
  Seeded.finishGlobalWrites space (effect, observed.heap)

/-- Use the existing positive same-run saved ledger. No frame builtins,
fixed or escaped descriptor acquires a new call route. -/
def runSeeded (space : Namespace) (context : Seeded.CallContext) (site : Site) : Seeded.Effect × Heap :=
  let observed := if context.frameBuiltins.isSome then SelectionFailure context.heap .unsupported else
    match select (seededLookup space) context.table
        (context.savedPublished.filter (fun closure => closure ∉ context.published)) site with
    | .error failure => SelectionFailure context.heap failure
    | .ok selected => runSelected (Seeded.callbackSession space context.heap) context.table context.fuel selected
  settleSeeded space site observed

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality
