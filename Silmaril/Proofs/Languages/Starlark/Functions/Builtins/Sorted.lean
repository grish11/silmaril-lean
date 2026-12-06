module

public import Silmaril.Languages.Starlark.Functions.Builtins.Sorted.Operational.Defs
import Silmaril.Languages.Starlark.Lists.Comparison.Thms
import Silmaril.Languages.Starlark.Lists.Iteration.Thms
import Silmaril.Languages.Starlark.Lists.StableSort.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Sorted

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.Iteration
open Silmaril.Languages.Starlark.Functions
open Silmaril.Languages.Starlark.Functions.Builtins

theorem before_iff (heap : Heap) (reverse : Bool) (a b : Value) (out : Except Error Bool) :
    SortedBefore heap reverse a b out ↔ sortedBefore heap reverse a b = out := by
  cases reverse with
  | false => exact Comparison.orderedAt_iff heap .lt Comparison.defaultDepth a b out
  | true => exact Comparison.orderedAt_iff heap .lt Comparison.defaultDepth b a out

theorem cursor_iff (reverse : Bool) (cursor : Cursor) (state : State) (out : Outcome Value) :
    SortsCursor reverse cursor state out ↔ sortedCursor reverse cursor state = out := by
  constructor
  · intro ran
    cases ran with
    | cutoff limit => simp [sortedCursor, Nat.not_le.mpr limit]
    | comparisonFault limit collected ordered | result limit collected ordered =>
      simp [sortedCursor, limit, StableSort.sort, (cursorCollects_iff_collect ..).mp collected,
        (StableSort.runs_iff (before_iff state.heap reverse) ..).mp ordered]
  · rintro rfl
    by_cases limit : cursor.remaining ≤ sortedLimit
    · have collected := (cursorCollects_iff_collect cursor cursor.collect).mpr rfl
      cases order : StableSort.sort (sortedBefore state.heap reverse) cursor.collect with
      | mk values fault =>
        have sorted := (StableSort.runs_iff (before_iff state.heap reverse) ..).mpr order
        cases fault with
        | none => simpa [sortedCursor, limit, order] using SortsCursor.result limit collected sorted
        | some => simpa [sortedCursor, limit, order] using SortsCursor.comparisonFault limit collected sorted
    · simpa [sortedCursor, limit] using (SortsCursor.cutoff (reverse := reverse) (state := state) (Nat.lt_of_not_ge limit))

theorem sorted_iff (state : State) (actual : Actual) (out : Outcome Value) :
    Sorts state actual out ↔ sortedCall actual state = out := by
  constructor
  · intro ran
    cases ran with
    | arguments checked => simp [sortedCall, checked]; rfl
    | readError checked read => simp [sortedCall, checked, sortedAt, bind, EStateM.bind, read]
    | result checked read sorted =>
      simp [sortedCall, checked, sortedAt, bind, EStateM.bind, read, (cursor_iff ..).mp sorted]
  · rintro rfl
    cases checked : sortedArgs actual with
    | error =>
      rw [sortedCall, checked]
      exact .arguments checked
    | ok pair =>
      obtain ⟨source, reverse⟩ := pair
      cases read : acquireIterator source state with
      | error => simpa [sortedCall, checked, sortedAt, bind, EStateM.bind, read] using Sorts.readError checked read
      | ok pair next =>
        obtain ⟨guard, cursor⟩ := pair
        simpa [sortedCall, checked, sortedAt, bind, EStateM.bind, read] using Sorts.result checked read
          ((cursor_iff reverse cursor (enterIterator next guard) _).mpr rfl)

theorem errors_preserve {state final : State} {actual : Actual} {error : Error}
    (ran : Sorts state actual (.error error final)) : final = state := by
  suffices ∀ out, Sorts state actual out →
      match out with | .ok _ _ => True | .error _ final => final = state from this _ ran
  intro out ran
  cases ran with
  | arguments => rfl
  | @readError source _ _ _ _ read =>
    simpa only [read, finishState] using acquireIterator_finishState source state
  | @result source _ guard _ _ _ _ read sorted =>
    have same := acquireIterator_finishState source state
    simp only [read, finishState] at same
    cases sorted with
    | cutoff | comparisonFault => cases guard <;> exact same
    | result => trivial

theorem restores (state : State) (actual : Actual) :
    (finishState (sortedCall actual state)).iterators = state.iterators := by
  suffices ∀ out, Sorts state actual out → (finishState out).iterators = state.iterators from
    this _ ((sorted_iff state actual _).mpr rfl)
  intro out ran
  cases ran with
  | arguments => rfl
  | @readError source _ _ _ _ read =>
    simpa only [read, finishState] using congrArg State.iterators (acquireIterator_finishState source state)
  | @result source _ _ _ _ out _ read _ =>
    have same := congrArg State.iterators (acquireIterator_finishState source state)
    simp only [read, finishState] at same
    cases out <;> exact same

theorem cursor_layout {reverse : Bool} {cursor : Cursor} {state final : State} {value : Value}
    (ran : SortsCursor reverse cursor state (.ok value final)) :
    ∃ values, value = .list state.heap.size ∧ final.heap = state.heap.push ⟨.list values, false⟩ ∧
      StableSort.Runs (SortedBefore state.heap reverse) cursor.collect [] none (values, none) ∧
      values.Perm cursor.collect := by
  cases ran with
  | result _ collected sorted =>
    rw [(cursorCollects_iff_collect ..).mp collected]
    exact ⟨_, rfl, rfl, sorted, StableSort.runs_perm sorted⟩

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Sorted
