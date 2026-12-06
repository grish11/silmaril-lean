module

public import Silmaril.Languages.Starlark.Functions.Builtins.Zip.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.IterableRows.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.Iteration.Synchronized.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists
open Lists.Iteration (Cursor acquireIterator enterIterator isIterable restoreIterators commonRemaining CollectsRows)

/-- Setup validates even columns to the right of an empty iterable, but
stops at the first invalid carrier or read failure. -/
inductive AcquiresZip : Nat → List Lists.Value → State → Outcome (List Cursor) → Prop where
  | empty (position : Nat) (state : State) : AcquiresZip position [] state (.ok [] state)
  | carrier {position : Nat} {value : Lists.Value} {rest : List Lists.Value} {state : State} :
      isIterable value = false → AcquiresZip position (value :: rest) state (.error (.zipIterable position value) state)
  | readError {position : Nat} {value : Lists.Value} {rest : List Lists.Value} {state next : State} {error : Error} :
      isIterable value = true → acquireIterator value state = .error error next →
      AcquiresZip position (value :: rest) state (.error error next)
  | tailError {position : Nat} {value : Lists.Value} {rest : List Lists.Value} {state next final : State}
      {guard : Option Address} {cursor : Cursor} {error : Error} :
      isIterable value = true → acquireIterator value state = .ok (guard, cursor) next →
      AcquiresZip (position + 1) rest (enterIterator next guard) (.error error final) →
      AcquiresZip position (value :: rest) state (.error error final)
  | column {position : Nat} {value : Lists.Value} {rest : List Lists.Value} {state next final : State}
      {guard : Option Address} {cursor : Cursor} {cursors : List Cursor} :
      isIterable value = true → acquireIterator value state = .ok (guard, cursor) next →
      AcquiresZip (position + 1) rest (enterIterator next guard) (.ok cursors final) →
      AcquiresZip position (value :: rest) state (.ok (cursor :: cursors) final)

inductive ZipsRows (cursors : List Cursor) (state : State) : Outcome Lists.Value → Prop where
  | cutoff : zipLimit < commonRemaining cursors →
      ZipsRows cursors state (.error (.zipWorkLimit (commonRemaining cursors)) state)
  | rows {rows : List (List Lists.Value)} {refs : List Lists.Value} {next : State} :
      commonRemaining cursors ≤ zipLimit → CollectsRows (commonRemaining cursors) cursors rows →
      AllocatesTupleRows state rows refs next → ZipsRows cursors state (allocate refs next)

inductive Zips (state : State) (values : List Lists.Value) : Outcome Lists.Value → Prop where
  | setupError {error : Error} {next : State} :
      AcquiresZip 1 values state (.error error next) →
      Zips state values (.error error { next with iterators := state.iterators })
  | run {cursors : List Cursor} {next : State} {out : Outcome Lists.Value} :
      AcquiresZip 1 values state (.ok cursors next) → ZipsRows cursors next out →
      Zips state values (restoreIterators state.iterators out)

end Silmaril.Languages.Starlark.Functions.Builtins
