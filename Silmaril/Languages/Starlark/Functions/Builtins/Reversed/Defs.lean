module

public import Silmaril.Languages.Starlark.Lists.Iteration.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists
open Lists.Iteration

/-- Bound eager materialization as for `enumerate` and `zip`. -/
def reversedLimit : Nat := 1024

/-- Keep dictionary keys as a projection of the existing ordered entry
spine. In particular, setup and a size refusal need not copy the keys. -/
def acquireReversed : Lists.Value → Meaning (Option Address × Cursor)
  | .dict address => (fun rows => (some address, .dictKeys rows)) <$> dictEntries address
  | source => acquireIterator source

/-- This length is the exact remaining yield count of an admitted cursor,
not a hint from a host iterator. No value is collected on refusal. -/
def reverseCursor (cursor : Cursor) : Meaning Lists.Value :=
  if cursor.remaining ≤ reversedLimit then allocate cursor.collect.reverse
  else throw (.reversedWorkLimit cursor.remaining)

/-- Validate the carrier before acquisition. Collect in yield order and
allocate a fresh mutable list with the references in reverse order. Hold
and retire the guard around both collection and publication. -/
def reversedAt (source : Lists.Value) : Meaning Lists.Value :=
  if isIterable source then do
    let (guard, cursor) ← acquireReversed source
    fun next => restoreIterators next.iterators (reverseCursor cursor (enterIterator next guard))
  else throw (.builtinType .reversed source)

end Silmaril.Languages.Starlark.Functions.Builtins
