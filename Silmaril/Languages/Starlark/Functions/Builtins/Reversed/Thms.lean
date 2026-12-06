module

public import Silmaril.Languages.Starlark.Functions.Builtins.Reversed.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Reversed

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists Lists.Iteration

theorem reversesCursor_iff (cursor : Cursor) (state : State) (out : Outcome Lists.Value) :
    ReversesCursor cursor state out ↔ reverseCursor cursor state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.reversesCursor_iff cursor state out

theorem reverses_iff (source : Lists.Value) (state : State) (out : Outcome Lists.Value) :
    Reverses source state out ↔ reversedAt source state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.reverses_iff source state out

/-- On failure the entire reached state is unchanged. On success only one
fresh mutable list is appended, containing the original references. -/
theorem reverses_exact {source : Lists.Value} {state : State} {out : Outcome Lists.Value}
    (ran : Reverses source state out) :
    match out with
    | .error _ reached => reached = state
    | .ok result reached => ∃ guard cursor values,
        acquireReversed source state = .ok (guard, cursor) state ∧ CursorCollects cursor values ∧
        values.length ≤ reversedLimit ∧ result = .list state.heap.size ∧
        reached = { state with heap := state.heap.push ⟨.list values.reverse, false⟩ } :=
  Proofs.Languages.Starlark.Functions.Builtins.reverses_exact ran

theorem reversed_iterators (source : Lists.Value) (state : State) :
    (finishState (reversedAt source state)).iterators = state.iterators :=
  Proofs.Languages.Starlark.Functions.Builtins.reversed_iterators source state

end Silmaril.Languages.Starlark.Functions.Builtins
