module

public import Silmaril.Languages.Python.Core.Closure.Call.Defs

/-! # Checked dispatch of a resolved positional call -/

@[expose] public section

namespace Silmaril.Languages.Python.Core.Closure.Dispatch

inductive CodeNamesProfile where
  | cpython3135ExecOptimize0
  | cpython373ExecOptimize0
  deriving DecidableEq, Repr

structure ProfiledCodeNames where
  profile : CodeNamesProfile
  names : List String
  deriving DecidableEq, Repr

/-- The compiler supplies a body and positional layout for the same frame. -/
structure Definition (Body : Layout → Type) (layout : Layout) where
  parameters : Parameters layout
  body : Body layout
  /-- Exact profiled `co_freevars` tuple for this checked definition. -/
  freevars : Option (List String) := none
  /-- Exact profiled `co_cellvars` tuple for this checked definition. -/
  cellvars : Option (List String) := none
  /-- Exact `co_names` tuple for the code's stated compiler profile. -/
  codeNames : Option ProfiledCodeNames := none
  /-- Exact profiled CPython 3.13.5 fast-local tuple for a module code read. -/
  varnames : Option (List String) := none
  /-- A sole positional collector occupies the verified single parameter slot. -/
  collectPositionals : Bool := false

structure Entry (Body : Layout → Type) where
  layout : Layout
  definition : Definition Body layout

abbrev CodeTable (Body : Layout → Type) := Nat → Option (Entry Body)

inductive Failure where
  | missingCode (key : Nat)
  | layoutMismatch (expected actual : Layout)
  | call (error : Closure.Failure)
  deriving DecidableEq, Repr

variable {Body Continuation : Layout → Type}

/-- Recover a body and parameter layout only when the table agrees with the
layout carried by the closure. -/
def resolve (table : CodeTable Body) (ref : CodeRef) :
    Except Failure (Definition Body ref.layout) :=
  match table ref.key with
  | none => .error (.missingCode ref.key)
  | some entry =>
    if same : entry.layout = ref.layout then .ok (same ▸ entry.definition)
    else .error (.layoutMismatch ref.layout entry.layout)

def Resolves (table : CodeTable Body) (ref : CodeRef) (definition : Definition Body ref.layout) : Prop :=
  table ref.key = some ⟨ref.layout, definition⟩

structure Active (Body Continuation : Layout → Type) where
  layout : Layout
  definition : Definition Body layout
  entered : Call.Entered Continuation layout

/-- At most sixteen exact scalar arguments are supported by this collector.
The whole tuple domain is checked before allocating any tuple or frame. -/
def prepareInputs {H : Type} (project : H → Heap)
    (pack : H → List Core.Module.TupleDispatch.Element → Value × H)
    (fn : Function) (definition : Definition Body fn.code.layout) (arguments : List Value)
    (heap : H) : Except Closure.Failure (List Value × H) :=
  match Call.firstDangling fn (project heap) with
  | some identity => .error (.danglingCell identity)
  | none =>
    if definition.collectPositionals then
      if definition.parameters.slots.length == 1 && decide (arguments.length ≤ 16) then
        match arguments.mapM Value.scalar? with
        | none => .error .unsupportedTupleElement
        | some scalars =>
          let (tuple, reached) := pack heap (scalars.map .scalar)
          .ok ([tuple], reached)
      else .error .unsupportedPreparedCall
    else .ok (arguments, heap)

def bindDefinition (fn : Function) (definition : Definition Body fn.code.layout)
    (arguments : List Value) (heap : Heap) : Except Closure.Failure (Call.Environment fn.code.layout) :=
  match prepareInputs id Heap.materializeFreshTuple fn definition arguments heap with
  | .error failure => .error failure
  | .ok (supplied, reached) => Call.bindPositional definition.parameters supplied (fn.freshFrame reached)

/-- Dispatch takes evaluated values. Body execution starts in the returned
callee environment, with the typed caller on its stack. -/
def dispatch (table : CodeTable Body) (callee : Value) (arguments : List Value)
    (heap : Heap) (caller : Call.Saved Continuation) (stack : List (Call.Saved Continuation)) :
    Except Failure (Active Body Continuation) :=
  match callee with
  | .localModule _ | .none | .int _ | .bool _ | .float64 _ | .text _ | .bytes _ | .exceptionInstance _ | .exceptionTypeTuple _ | .updateSequence _ | .flatList _ | .flatListData .. | .nestedListData .. | .dictionaryView _ | .dictionaryViewData .. | .stockSet _ | .stockSetData _ | .tuple _ | .functionTuple .. | .tupleObject _
  | .dictionary _ | .dictionaryData _ | .namespaceDictionaryData _ | .linkedInstanceData .. | .stockObject _ | .linkedInstance _ | .tupleIterator _ | .listIterator _ | .tupleIteratorData _ | .listIteratorData _ => .error (.call (.defined .notCallable))
  | .exceptionClass _ | .linkedClass _ | .boundMethod _ | .stockObjectClass | .stockTypeClass | .assertEqualHelper | .assertIsHelper | .assertIsNotHelper | .assertTrueHelper | .assertFalseHelper | .assertFailHelper | .stockHasattr | .stockIsinstance | .stockBuiltin _ | .stockStrClass | .stockBoolClass | .stockListClass | .stockDictClass | .stockSetClass | .assertInHelper | .assertNotInHelper | .stockIterator _ | .boundIteratorNext _ | .boundDictionary .. | .assertRaisesHelper _ => .error (.call .unsupportedCallable)
  | .function fn =>
    match resolve table fn.code with
    | .error error => .error error
    | .ok definition =>
      match bindDefinition fn definition arguments heap with
      | .error error => .error (.call error)
      | .ok environment => .ok ⟨fn.code.layout, definition, ⟨environment, caller :: stack⟩⟩

/-- A successful dispatch reads a well-typed code entry and binds the
positional arguments by the ordered write relation. -/
inductive Dispatches (table : CodeTable Body) (arguments : List Value) (heap : Heap)
    (caller : Call.Saved Continuation) (stack : List (Call.Saved Continuation)) :
    Value → Active Body Continuation → Prop where
  | function {fn : Function} {definition : Definition Body fn.code.layout}
      {environment : Call.Environment fn.code.layout} {supplied : List Value} {reached : Heap}
      (code : Resolves table fn.code definition)
      (prepared : prepareInputs id Heap.materializeFreshTuple fn definition arguments heap = .ok (supplied, reached))
      (arity : supplied.length = definition.parameters.slots.length)
      (writes : Call.Writes (definition.parameters.slots.zip supplied) (fn.freshFrame reached) environment) :
      Dispatches table arguments heap caller stack (.function fn)
        ⟨fn.code.layout, definition, ⟨environment, caller :: stack⟩⟩

end Silmaril.Languages.Python.Core.Closure.Dispatch
