module

public import Silmaril.Languages.Starlark.Functions.Builtins.Sorted.Defs
public import Silmaril.Languages.Starlark.Lists.Comparison.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.Iteration.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.StableSort.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists
open Lists.Iteration (Cursor CursorCollects acquireIterator enterIterator restoreIterators)

@[expose] def SortedBefore (heap : Heap) (reverse : Bool) (left right : Lists.Value) (out : Except Error Bool) : Prop :=
  if reverse then Comparison.OrderedAt heap .lt Comparison.defaultDepth right left out
  else Comparison.OrderedAt heap .lt Comparison.defaultDepth left right out

inductive SortsCursor (reverse : Bool) (cursor : Cursor) (state : State) : Outcome Lists.Value → Prop where
  | cutoff : sortedLimit < cursor.remaining →
      SortsCursor reverse cursor state (.error (.sortedWorkLimit cursor.remaining) state)
  | comparisonFault {values ordered : List Lists.Value} {error : Error} :
      cursor.remaining ≤ sortedLimit → CursorCollects cursor values →
      StableSort.Runs (SortedBefore state.heap reverse) values [] none (ordered, some error) →
      SortsCursor reverse cursor state (.error error state)
  | result {values ordered : List Lists.Value} :
      cursor.remaining ≤ sortedLimit → CursorCollects cursor values →
      StableSort.Runs (SortedBefore state.heap reverse) values [] none (ordered, none) →
      SortsCursor reverse cursor state (allocate ordered state)

/-- Typed unpacking precedes acquisition, so parameter faults and unsupported
keys have no cursor effects. Sorting holds the guard until retirement. -/
inductive Sorts (state : State) (actual : Actual) : Outcome Lists.Value → Prop where
  | arguments {error : Error} : sortedArgs actual = .error error → Sorts state actual (.error error state)
  | readError {source : Lists.Value} {reverse : Bool} {error : Error} {next : State} :
      sortedArgs actual = .ok (source, reverse) → acquireIterator source state = .error error next →
      Sorts state actual (.error error next)
  | result {source : Lists.Value} {reverse : Bool} {guard : Option Address} {cursor : Cursor}
      {next : State} {out : Outcome Lists.Value} :
      sortedArgs actual = .ok (source, reverse) → acquireIterator source state = .ok (guard, cursor) next →
      SortsCursor reverse cursor (enterIterator next guard) out →
      Sorts state actual (restoreIterators next.iterators out)

end Silmaril.Languages.Starlark.Functions.Builtins
