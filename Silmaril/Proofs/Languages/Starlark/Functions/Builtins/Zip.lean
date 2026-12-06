module

public import Silmaril.Languages.Starlark.Functions.Builtins.Zip.Operational.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.IterableRows.Thms
import Silmaril.Languages.Starlark.Lists.Iteration.Synchronized.Thms
import Silmaril.Languages.Starlark.Lists.Iteration.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Zip

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.Iteration
open Silmaril.Languages.Starlark.Functions.Builtins

private theorem acquires_sound {position : Nat} {values : List Value} {state : State} {out : Outcome (List Cursor)}
    (ran : AcquiresZip position values state out) : zipAcquire position values state = out := by
  induction ran with
  | empty => rfl
  | carrier admitted => simp [zipAcquire, admitted]; rfl
  | readError admitted read => simp [zipAcquire, admitted, read, bind, EStateM.bind]
  | tailError admitted read _ ih | column admitted read _ ih =>
    simp [zipAcquire, admitted, read, bind, EStateM.bind, ih, pure, EStateM.pure]

private theorem acquires_complete (position : Nat) (values : List Value) (state : State) :
    AcquiresZip position values state (zipAcquire position values state) := by
  induction values generalizing position state with
  | nil => exact .empty _ _
  | cons value rest ih =>
    cases admitted : isIterable value with
    | false =>
      simp only [zipAcquire, admitted, Bool.false_eq_true, ite_false]
      exact .carrier admitted
    | true =>
      cases read : acquireIterator value state with
      | error => simpa [zipAcquire, admitted, read, bind, EStateM.bind] using
          (AcquiresZip.readError (position := position) (rest := rest) admitted read)
      | ok pair next =>
        obtain ⟨guard, cursor⟩ := pair
        have tail := ih (position + 1) (enterIterator next guard)
        cases zipped : zipAcquire (position + 1) rest (enterIterator next guard) with
        | error =>
          rw [zipped] at tail
          simpa [zipAcquire, admitted, read, bind, EStateM.bind, zipped] using AcquiresZip.tailError admitted read tail
        | ok =>
          rw [zipped] at tail
          simpa [zipAcquire, admitted, read, bind, EStateM.bind, zipped, pure, EStateM.pure] using
            AcquiresZip.column admitted read tail

theorem acquires_iff (position : Nat) (values : List Value) (state : State) (out : Outcome (List Cursor)) :
    AcquiresZip position values state out ↔ zipAcquire position values state = out :=
  ⟨acquires_sound, fun h => h ▸ acquires_complete position values state⟩

theorem rows_iff (cursors : List Cursor) (state : State) (out : Outcome Value) :
    ZipsRows cursors state out ↔ zipRows cursors state = out := by
  constructor
  · intro ran
    cases ran with
    | cutoff limit => rw [zipRows, ite_eq_right (Nat.not_le.mpr limit)]; rfl
    | rows bound collected allocated =>
      simp [zipRows, bound, (collectsRows_iff ..).mp collected, (allocatesTupleRows_iff ..).mp allocated, bind, EStateM.bind]
  · rintro rfl
    by_cases bound : commonRemaining cursors ≤ zipLimit
    · obtain ⟨_, _, ran⟩ := allocatesTupleRows_total (synchronizedRows (commonRemaining cursors) cursors) state
      simpa [zipRows, bound, (allocatesTupleRows_iff ..).mp ran, bind, EStateM.bind] using
        ZipsRows.rows bound ((collectsRows_iff ..).mpr rfl) ran
    · rw [zipRows, ite_eq_right bound]
      exact .cutoff (Nat.lt_of_not_ge bound)

theorem zip_iff (state : State) (values : List Value) (out : Outcome Value) :
    Zips state values out ↔ zipAt values state = out := by
  constructor
  · intro ran
    cases ran with
    | setupError setup => simp [zipAt, acquires_sound setup, bind, EStateM.bind, restoreIterators]
    | run setup rows => simp [zipAt, acquires_sound setup, bind, EStateM.bind, (rows_iff ..).mp rows]
  · rintro rfl
    cases setup : zipAcquire 1 values state with
    | error => simpa [zipAt, setup, bind, EStateM.bind, restoreIterators] using
        Zips.setupError ((acquires_iff ..).mpr setup)
    | ok => simpa [zipAt, setup, bind, EStateM.bind] using
        Zips.run ((acquires_iff ..).mpr setup) ((rows_iff ..).mpr rfl)

private theorem enter_retire (state : State) (guard : Option Address) (stack : List Address) :
    { enterIterator state guard with iterators := stack } = { state with iterators := stack } := by
  cases guard <;> rfl

private theorem acquire_readonly {value : Value} {state : State} {out : Outcome (Option Address × Cursor)}
    (read : acquireIterator value state = out) : finishState out = state :=
  read ▸ acquireIterator_finishState value state

/-- Acquisition can enter guards but cannot write any other part of the state. -/
theorem acquires_readonly {position : Nat} {values : List Value} {state : State} {out : Outcome (List Cursor)}
    (ran : AcquiresZip position values state out) : { finishState out with iterators := state.iterators } = state := by
  induction ran with
  | empty | carrier => rfl
  | readError _ read =>
    have kept := acquire_readonly read
    cases kept
    rfl
  | @tailError _ _ _ before next _ _ _ _ _ read _ ih | @column _ _ _ before next _ _ _ _ _ read _ ih =>
    have kept : next = before := acquire_readonly read
    subst next
    have retired := congrArg (fun s : State => { s with iterators := before.iterators }) ih
    simpa only [finishState, enter_retire] using retired

theorem errors_preserve {state final : State} {values : List Value} {error : Error}
    (ran : Zips state values (.error error final)) : final = state := by
  suffices ∀ out, Zips state values out →
      match out with | .ok _ _ => True | .error _ final => final = state from this _ ran
  intro out zipped
  cases zipped with
  | setupError setup => exact acquires_readonly setup
  | run setup rows =>
    have kept := acquires_readonly setup
    cases rows with
    | cutoff => exact kept
    | rows => trivial

theorem restores (state : State) (values : List Value) : (finishState (zipAt values state)).iterators = state.iterators := by
  unfold zipAt
  cases (zipAcquire 1 values >>= zipRows) state <;> rfl

theorem rows_layout {cursors : List Cursor} {state final : State} {value : Value}
    (ran : ZipsRows cursors state (.ok value final)) :
    let rows := synchronizedRows (commonRemaining cursors) cursors
    let address := state.heap.size + commonRemaining cursors
    value = .list address ∧
      final.heap.size = address + 1 ∧
      (∀ i, i < state.heap.size → final.heap[i]? = state.heap[i]?) ∧
      final.heap[address]? = some ⟨.list (tupleRowRefs state.heap.size rows), false⟩ ∧
      tupleRowFields final.heap state.heap.size rows := by
  cases ran with
  | rows _ collected allocated =>
    obtain ⟨identity, layout⟩ := materializedTupleRows_layout allocated
    have collected' := (collectsRows_iff ..).mp collected
    refine ⟨?_, ?_⟩
    · simpa only [allocate, ← collected', synchronizedRows_common_length] using (EStateM.Result.ok.inj identity).1
    · simpa only [allocate, finishState, ← collected', synchronizedRows_common_length] using layout

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Zip
