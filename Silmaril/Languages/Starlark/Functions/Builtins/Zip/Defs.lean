module

public import Silmaril.Languages.Starlark.Functions.Builtins.IterableRows.Defs
public import Silmaril.Languages.Starlark.Lists.Iteration.Synchronized.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists
open Lists.Iteration (Cursor acquireIterator enterIterator isIterable restoreIterators commonRemaining synchronizedRows)

/-- Acquire all columns left to right before considering their lengths. The
running state owns one guard per guarded occurrence, even for aliases. -/
def zipAcquire : Nat → List Lists.Value → Meaning (List Cursor)
  | _, [] => pure []
  | position, value :: rest =>
    if isIterable value then do
      let (guard, cursor) ← acquireIterator value
      let cursors ← fun state => zipAcquire (position + 1) rest (enterIterator state guard)
      pure (cursor :: cursors)
    else throw (.zipIterable position value)

/-- This caps result rows, not any individual input or the number of columns. -/
def zipLimit : Nat := 1024

def zipRows (cursors : List Cursor) : Meaning Lists.Value :=
  let count := commonRemaining cursors
  if count ≤ zipLimit then
    allocateTupleRows (synchronizedRows count cursors) >>= allocate
  else throw (.zipWorkLimit count)

/-- No callbacks run between setup and retirement. Restore the incoming
stack both after materialization and after a partial setup or cutoff. -/
def zipAt (values : List Lists.Value) : Meaning Lists.Value := fun state =>
  restoreIterators state.iterators ((zipAcquire 1 values >>= zipRows) state)

end Silmaril.Languages.Starlark.Functions.Builtins
