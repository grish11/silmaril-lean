module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.Defs
public import Silmaril.Languages.Python.Core.Closure.TupleEquality.Defs
public import Silmaril.Languages.Python.Core.Closure.Finite.Executor.Defs

/-! A standalone continuation, not an instruction in either module runner. -/

@[expose] public section

namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality

open Core.Closure (Heap Value Function Frame Layout)
open Core.Closure.Executor (CodeTable Body Event Fault)
open Core.Module.Functions (Session TopFunction)
open Core.Module.SeededCall (Namespace)
open Core.Module.TupleDispatch (Element)

structure Site where
  outer : String
  inner : String
  actuals : List Int
  expected : List Int

/-- Only the discarded named call with a closed exact-integer expectation. -/
def Site.check? (destination : Core.Module.Functions.Destination) (outer : String) : List Argument → Option Site
  | [.call inner operands, .argumentTuple items] => do
    let .discard := destination | none
    let actuals ← operands.mapM fun | .literal (.int n) => some n | _ => none
    let expected ← items.mapM fun | .literal (.int n) => some n | _ => none
    if actuals.length ≤ 3 ∧ 0 < expected.length ∧ expected.length ≤ 3 then
      some ⟨outer, inner, actuals, expected⟩
    else none
  | _ => none

/-- The scoped continuation supports the checked fresh return, not an
arbitrary saved-default body, collector, or closure. -/
def returnProfile {layout : Layout} (definition : Core.Closure.Dispatch.Definition Body layout) : Bool :=
  Seeded.savedDiscardProfile definition && !definition.exactNullary && layout.owned == 0 && layout.captures == 0 &&
    (match definition.body with
    | .ret (.trackedTuple items false) =>
      !items.isEmpty && decide (items.length ≤ 3) && items.all (fun | .read (.local _) => true | _ => false)
    | _ => false)

inductive Stop where
  | raised (error : Core.Closure.RuntimeError)
  | unsupported
  | publicationFault (error : Core.Closure.Dispatch.Failure)
  | executorFault (error : Fault)
  | cutoff
  deriving Repr

inductive Helper where
  | assertEqual
  deriving DecidableEq, Repr

structure Selected where
  site : Site
  helper : Helper
  closure : Function

/-- Do not replace a present nonmatching value with a stock helper. The
inner lookup is reached only after the selected descriptor was recognized. -/
def select (lookup : String → Except Stop Value) (table : CodeTable) (published : List Function)
    (site : Site) : Except Stop Selected := do
  let .assertEqualHelper ← lookup site.outer | throw .unsupported
  let .function closure ← lookup site.inner | throw .unsupported
  unless closure ∈ published ∧ closure.closureTuple.isNone do throw .unsupported
  let .ok definition := Core.Closure.Dispatch.resolve table closure.code | throw .unsupported
  unless returnProfile definition do throw .unsupported
  unless site.actuals.length ≤ 3 ∧ 0 < site.expected.length ∧ site.expected.length ≤ 3 do throw .unsupported
  return ⟨site, .assertEqual, closure⟩

def ordinaryLookup (session : Session) (name : String) : Except Stop Value :=
  (session.heap.lookupGlobal session.globals name).elim (.error (.raised (.nameError name))) .ok

/-- The returned values are those supplied to the reached helper, not
integer lists converted back into new tuple objects. -/
structure HelperObservation where
  descriptor : Helper
  actual : Value
  expected : Value
  comparison : Core.Closure.TupleEquality.Comparison

def HelperObservation.result (observation : HelperObservation) : Except Stop Unit :=
  match observation.comparison with
  | .equal => .ok ()
  | .unequal .. =>
    match observation.actual, observation.expected with
    | .tupleObject actual, .tuple expected => .error (.raised (.raisedInstance (.assertionTuplePair actual expected)))
    | _, _ => .error (.executorFault .unsupportedEqualityOperands)

structure Observation where
  completion : Except Stop Unit
  heap : Heap
  events : List Event := []
  inner : Option (Except Core.Closure.RuntimeError Value) := none
  helper : Option HelperObservation := none

def SelectionFailure (heap : Heap) (stop : Stop) : Observation := ⟨.error stop, heap, [], none, none⟩

def expectation (globals : Core.Closure.Executor.GlobalLookup) (heap : Heap) (items : List Int) : Except Core.Closure.Failure Value :=
  let frame : Frame ⟨0, 0, 0⟩ := ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩
  Core.Closure.Executor.evalArgumentTupleIn globals heap frame (items.map fun n => .literal (.int n))

/-- A suspended, faulted or Python-error return never evaluates the
expectation. An unsupported comparison isn't a helper observation. -/
def settle (selected : Selected) (globals : Core.Closure.Executor.GlobalLookup) (events : List Event) : Core.Closure.Executor.State → Observation
  | .finished heap (.ok actual) =>
    match expectation globals heap selected.site.expected with
    | .error _ => ⟨.error (.executorFault .unsupportedEqualityOperands), heap, events, some (.ok actual), none⟩
    | .ok expected =>
      match Core.Closure.TupleEquality.compare heap actual expected with
      | .error _ => ⟨.error (.executorFault .unsupportedEqualityOperands), heap, events, some (.ok actual), none⟩
      | .ok comparison =>
        let helper : HelperObservation := ⟨selected.helper, actual, expected, comparison⟩
        ⟨helper.result, heap, events, some (.ok actual), some helper⟩
  | .finished heap (.error error) => ⟨.error (.raised error), heap, events, some (.error error), none⟩
  | .faulted heap _ fault => ⟨.error (.executorFault fault), heap, events, none, none⟩
  | .running heap .. | .delivering heap .. | .receiving heap .. => ⟨.error .cutoff, heap, events, none, none⟩

def callerFrame : Frame ⟨1, 0, 0⟩ := ⟨fun _ => none, Fin.elim0, Fin.elim0⟩

def callerBody (selected : Selected) : Body ⟨1, 0, 0⟩ :=
  let slot : Core.Closure.Slot ⟨1, 0, 0⟩ := .local 0
  .call slot (.literal (.function selected.closure))
    (selected.site.actuals.map fun n => .literal (.int n)) (.ret (.read slot))

def runSelected (session : Session) (table : CodeTable) (fuel : Nat) (selected : Selected) : Observation :=
  let (events, reached) := Core.Closure.Executor.runPrefixWith table session.globals session.classBuilder fuel
    (.running session.heap callerFrame (callerBody selected) [])
  settle selected session.globals events reached

/-- The standalone Ordinary route has positive evidence in the same run:
perform the checked publication, then use only that publication's descriptor.
The caller supplies the reached pre-publication session, not a function token. -/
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
