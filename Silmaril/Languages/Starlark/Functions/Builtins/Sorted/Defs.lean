module

public import Silmaril.Languages.Starlark.Functions.Arguments.Defs
public import Silmaril.Languages.Starlark.Lists.Comparison.Defs
public import Silmaril.Languages.Starlark.Lists.StableSort.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists
open Lists.Iteration (Cursor isIterable acquireIterator enterIterator restoreIterators)

inductive SortParameter where
  | iterable | key | reverse
  deriving DecidableEq

def SortParameter.ofName : String → Option SortParameter
  | "iterable" => some .iterable
  | "key" => some .key
  | "reverse" => some .reverse
  | _ => none

structure SortSlots where
  source : Option Lists.Value := none
  keySupplied : Bool := false
  reverse : Option Bool := none

def SortSlots.has (slots : SortSlots) : SortParameter → Bool
  | .iterable => slots.source.isSome
  | .key => slots.keySupplied
  | .reverse => slots.reverse.isSome

def SortSlots.set (slots : SortSlots) (parameter : SortParameter) (value : Lists.Value) : Except Error SortSlots :=
  match parameter, value with
  | .iterable, value =>
    if isIterable value then .ok { slots with source := some value }
    else .error (.builtinType .sorted value)
  | .key, .function _ | .key, .builtin _ => .ok { slots with keySupplied := true }
  | .key, value => .error (.sortedKeyType value)
  | .reverse, .scalar (.bool flag) => .ok { slots with reverse := some flag }
  | .reverse, value => .error (.sortedReverseType value)

def SortSlots.keyword (slots : SortSlots) (entry : String × Lists.Value) : Except Error SortSlots := do
  let (name, value) := entry
  let some parameter := SortParameter.ofName name | throw (.unexpectedKeyword name)
  if slots.has parameter then throw (.multipleArgumentValues name)
  slots.set parameter value

/-- Like Go's typed unpacking, validate positional parameters first (after
checking for too many), then keywords in call order, then required slots.
An explicitly supplied callable key is outside this slice, even when empty. -/
def sortedArgs (actual : Actual) : Except Error (Lists.Value × Bool) := do
  if actual.positional.length > 3 then throw (.builtinArity .sorted 1 3 actual.positional.length)
  let fields := ([.iterable, .key, .reverse] : List SortParameter).zip actual.positional
  let slots ← fields.foldlM (fun slots (parameter, value) => slots.set parameter value) ({} : SortSlots)
  let slots ← actual.keywords.foldlM SortSlots.keyword slots
  let some source := slots.source | throw (.missingArguments ["iterable"])
  if slots.keySupplied then throw .sortedKeyUnsupported
  return (source, slots.reverse.getD false)

/-- The pinned Go stable-sort implementation uses adjacent insertion for
at most 20 elements. The cap makes its observable comparison-fault order
part of this slice without also modeling its merge schedule. -/
def sortedLimit : Nat := 20

def sortedBefore (heap : Heap) (reverse : Bool) (left right : Lists.Value) : Except Error Bool :=
  if reverse then Comparison.orderedAt heap .lt Comparison.defaultDepth right left
  else Comparison.orderedAt heap .lt Comparison.defaultDepth left right

def sortedCursor (reverse : Bool) (cursor : Cursor) : Meaning Lists.Value := fun state =>
  if cursor.remaining ≤ sortedLimit then
    match StableSort.sort (sortedBefore state.heap reverse) cursor.collect with
    | (_, some error) => .error error state
    | (values, none) => allocate values state
  else .error (.sortedWorkLimit cursor.remaining) state

/-- The acquired guard is held through collection and ordering, then the
incoming stack is restored on success and all faults. -/
def sortedAt (source : Lists.Value) (reverse : Bool) : Meaning Lists.Value := do
  let (guard, cursor) ← acquireIterator source
  fun state => restoreIterators state.iterators (sortedCursor reverse cursor (enterIterator state guard))

def sortedCall (actual : Actual) : Meaning Lists.Value :=
  match sortedArgs actual with
  | .error error => throw error
  | .ok (source, reverse) => sortedAt source reverse

end Silmaril.Languages.Starlark.Functions.Builtins
