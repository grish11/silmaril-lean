module

public import Silmaril.Languages.Starlark.Functions.Builtins.Reversed.Defs
public import Silmaril.Languages.Starlark.Lists.Iteration.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists
open Lists.Iteration

/-- A cutoff has no cursor-step or allocation premise. A successful step
sequence saves the actual references and appends exactly one mutable cell. -/
inductive ReversesCursor (cursor : Cursor) (state : State) : Outcome Lists.Value → Prop where
  | cutoff : reversedLimit < cursor.remaining →
      ReversesCursor cursor state (.error (.reversedWorkLimit cursor.remaining) state)
  | result {values : List Lists.Value} :
      cursor.remaining ≤ reversedLimit → CursorCollects cursor values →
      ReversesCursor cursor state (.ok (.list state.heap.size)
        { state with heap := state.heap.push ⟨.list values.reverse, false⟩ })

inductive Reverses (source : Lists.Value) (state : State) : Outcome Lists.Value → Prop where
  | carrier : isIterable source = false → Reverses source state (.error (.builtinType .reversed source) state)
  | readError {error : Error} {next : State} :
      isIterable source = true → acquireReversed source state = .error error next →
      Reverses source state (.error error next)
  | reached {guard : Option Address} {cursor : Cursor} {next : State} {out : Outcome Lists.Value} :
      isIterable source = true → acquireReversed source state = .ok (guard, cursor) next →
      ReversesCursor cursor (enterIterator next guard) out →
      Reverses source state (restoreIterators next.iterators out)

end Silmaril.Languages.Starlark.Functions.Builtins
