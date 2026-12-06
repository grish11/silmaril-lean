module

public import Silmaril.Languages.Starlark.Functions.Builtins.Reversed.Operational.Defs
import Silmaril.Languages.Starlark.Lists.Iteration.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.Iteration
open Silmaril.Languages.Starlark.Functions.Builtins

private theorem acquireReversed_state (source : Value) (state : State) :
    finishState (acquireReversed source state) = state := by
  cases source <;> simp only [acquireReversed.eq_def]
  all_goals try exact acquireIterator_finishState _ _
  rw [map_finishState]
  exact projectCell_finishState _ _ _

theorem reversesCursor_iff (cursor : Cursor) (state : State) (out : Outcome Value) :
    ReversesCursor cursor state out ↔ reverseCursor cursor state = out := by
  constructor
  · intro ran
    cases ran with
    | cutoff large => simp only [reverseCursor, Nat.not_le.mpr large, ite_false]; rfl
    | result small read =>
      simp only [reverseCursor, small, ite_true, (cursorCollects_iff_collect ..).mp read]
      rfl
  · rintro rfl
    unfold reverseCursor
    split
    · exact .result (by assumption) ((cursorCollects_iff_collect ..).mpr rfl)
    · exact .cutoff (Nat.lt_of_not_ge (by assumption))

theorem reverses_iff (source : Value) (state : State) (out : Outcome Value) :
    Reverses source state out ↔ reversedAt source state = out := by
  constructor
  · intro ran
    cases ran with
    | carrier refused => simp [reversedAt, refused]; rfl
    | readError valid read => simp [reversedAt, valid, bind, EStateM.bind, read]
    | reached valid read ran =>
      simp [reversedAt, valid, bind, EStateM.bind, read, (reversesCursor_iff ..).mp ran]
  · rintro rfl
    cases valid : isIterable source with
    | false =>
      simp only [reversedAt, valid, Bool.false_eq_true, ite_false]
      exact .carrier valid
    | true =>
      cases read : acquireReversed source state with
      | error error next =>
        simpa [reversedAt, valid, bind, EStateM.bind, read] using Reverses.readError valid read
      | ok pair next =>
        obtain ⟨guard, cursor⟩ := pair
        simpa [reversedAt, valid, bind, EStateM.bind, read] using
          Reverses.reached valid read ((reversesCursor_iff cursor (enterIterator next guard) _).mpr rfl)

theorem reverses_exact {source : Value} {state : State} {out : Outcome Value}
    (ran : Reverses source state out) :
    match out with
    | .error _ reached => reached = state
    | .ok result reached => ∃ guard cursor values,
        acquireReversed source state = .ok (guard, cursor) state ∧ CursorCollects cursor values ∧
        values.length ≤ reversedLimit ∧ result = .list state.heap.size ∧
        reached = { state with heap := state.heap.push ⟨.list values.reverse, false⟩ } := by
  cases ran with
  | carrier => rfl
  | readError _ read => simpa only [read, finishState] using acquireReversed_state source state
  | @reached guard cursor next _ _ read ran =>
    have same : next = state := by simpa only [read, finishState] using acquireReversed_state source state
    subst next
    cases ran with
    | cutoff => cases guard <;> rfl
    | result small collects =>
      refine ⟨guard, cursor, _, read, collects, ?_, ?_, ?_⟩
      · rw [cursorCollects_length collects]; exact small
      all_goals cases guard <;> rfl

theorem reversed_iterators (source : Value) (state : State) :
    (finishState (reversedAt source state)).iterators = state.iterators := by
  suffices ∀ out, Reverses source state out → (finishState out).iterators = state.iterators from
    this _ ((reverses_iff source state _).mpr rfl)
  intro out ran
  cases out with
  | error error reached => rw [show reached = state from reverses_exact ran]; rfl
  | ok value reached => obtain ⟨_, _, _, _, _, _, _, rfl⟩ := reverses_exact ran; rfl

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
