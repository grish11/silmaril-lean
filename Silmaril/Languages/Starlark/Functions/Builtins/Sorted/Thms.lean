module

public import Silmaril.Languages.Starlark.Functions.Builtins.Sorted.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Sorted

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists Lists.Iteration

theorem sortedBefore_iff (heap : Heap) (reverse : Bool) (a b : Lists.Value) (out : Except Error Bool) :
    SortedBefore heap reverse a b out ↔ sortedBefore heap reverse a b = out :=
  Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Sorted.before_iff heap reverse a b out

theorem sortsCursor_iff (reverse : Bool) (cursor : Cursor) (state : State) (out : Outcome Lists.Value) :
    SortsCursor reverse cursor state out ↔ sortedCursor reverse cursor state = out :=
  Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Sorted.cursor_iff reverse cursor state out

/-- Argument, acquisition, comparison and allocation phases agree on their
complete reached state. Comparison faults return the last reached error. -/
theorem sorts_iff (state : State) (actual : Actual) (out : Outcome Lists.Value) :
    Sorts state actual out ↔ sortedCall actual state = out :=
  Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Sorted.sorted_iff state actual out

/-- No result allocation or heap write survives a fault or work cutoff. -/
theorem sorts_error_preserves {state final : State} {actual : Actual} {error : Error}
    (ran : Sorts state actual (.error error final)) : final = state :=
  Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Sorted.errors_preserve ran

theorem sorted_iterators (state : State) (actual : Actual) :
    (finishState (sortedCall actual state)).iterators = state.iterators :=
  Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Sorted.restores state actual

/-- The entire old heap is preserved; only one fresh mutable list is
allocated. Its fields permute the exact yielded objects and its run supplies
the stable tie-subsequence law `StableSort.runs_ties`. -/
theorem sortsCursor_layout {reverse : Bool} {cursor : Cursor} {state final : State} {value : Lists.Value}
    (ran : SortsCursor reverse cursor state (.ok value final)) :
    ∃ values, value = .list state.heap.size ∧ final.heap = state.heap.push ⟨.list values, false⟩ ∧
      StableSort.Runs (SortedBefore state.heap reverse) cursor.collect [] none (values, none) ∧
      values.Perm cursor.collect :=
  Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Sorted.cursor_layout ran

end Silmaril.Languages.Starlark.Functions.Builtins
