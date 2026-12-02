module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringJoin.Operational.Defs
import Silmaril.Languages.Starlark.Lists.Iteration.Thms
import Init.Data.String.Lemmas.Intercalate

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.Iteration

private theorem texts_eq {cursor : Cursor} {out : Except Error (List String)}
    (ran : JoinTexts cursor out) (reversed : List String) :
    collectJoinTexts cursor reversed = out.map (reversed.reverse ++ ·) := by
  induction ran generalizing reversed with
  | done step =>
    rw [collectJoinTexts, step]
    simp [Except.map]
  | @badType cursor rest value step invalid =>
    rw [collectJoinTexts, step]
    cases value <;> first | exact (invalid _ rfl).elim | rfl
  | @text cursor rest text out step _ ih =>
    rw [collectJoinTexts, step]
    change collectJoinTexts rest (text :: reversed) = _
    rw [ih]
    cases out <;> simp [Except.map, List.reverse_cons, List.append_assoc]

private theorem texts_total (cursor : Cursor) : ∃ out, JoinTexts cursor out := by
  cases step : cursor.advance with
  | none => exact ⟨_, .done step⟩
  | some item =>
    obtain ⟨value, rest⟩ := item
    cases value with
    | string text =>
      obtain ⟨_, ran⟩ := texts_total rest
      exact ⟨_, .text step ran⟩
    | _ => exact ⟨_, .badType step (by intro _ eq; cases eq)⟩
termination_by cursor.remaining
decreasing_by exact Cursor.advance_decreases step

private theorem byte_size (separator : String) (texts : List String) :
    joinedByteSize separator texts = (separator.intercalate texts).utf8ByteSize := by
  induction texts with
  | nil => simp [joinedByteSize]
  | cons first rest ih =>
    cases rest with
    | nil => simp [joinedByteSize]
    | cons next tail =>
      rw [String.intercalate_cons_cons, String.utf8ByteSize_append, String.utf8ByteSize_append, ← ih]
      simp [joinedByteSize, Nat.mul_succ]
      omega

private theorem result_eq {separator : String} {cursor : Cursor} {out : Except Error String}
    (ran : JoinResults separator cursor out) : stringJoinQuery separator cursor = out := by
  cases ran with
  | elementError texts =>
    simp [stringJoinQuery, texts_eq texts [], Except.map, bind, Except.bind]
  | tooLarge texts size =>
    simp [stringJoinQuery, texts_eq texts [], Except.map, bind, Except.bind, checkSequenceSize,
      byte_size, Nat.not_le.mpr size]
  | joined texts size =>
    simp [stringJoinQuery, texts_eq texts [], Except.map, bind, Except.bind, checkSequenceSize,
      byte_size, size]
    rfl

private theorem result_total (separator : String) (cursor : Cursor) : ∃ out, JoinResults separator cursor out := by
  obtain ⟨result, texts⟩ := texts_total cursor
  cases result with
  | error => exact ⟨_, .elementError texts⟩
  | ok parts =>
    by_cases fits : (separator.intercalate parts).utf8ByteSize ≤ sequenceSizeLimit
    · exact ⟨_, .joined texts fits⟩
    · exact ⟨_, .tooLarge texts (Nat.lt_of_not_ge fits)⟩

private theorem join_eq {state : State} {separator : String} {source : Value} {out : Outcome Value}
    (ran : StringJoins state separator source out) : stringJoinAt separator source state = out := by
  cases ran with
  | notIterable read => simp [stringJoinAt, read]
  | readError read other => simp [stringJoinAt, read, other]
  | @cursor guard cursor reached result read scan =>
    rw [stringJoinAt, read]
    change restoreIterators reached.iterators
      (fromExcept ((stringJoinQuery separator cursor).map Value.string) (enterIterator reached guard)) = _
    rw [result_eq scan]
    cases result <;> cases guard <;> rfl

theorem stringJoins_iff_stringJoinAt (state : State) (separator : String) (source : Value) (out : Outcome Value) :
    StringJoins state separator source out ↔ stringJoinAt separator source state = out := by
  constructor
  · exact join_eq
  · intro eq
    suffices ∃ reached, StringJoins state separator source reached by
      obtain ⟨_, ran⟩ := this
      exact ((join_eq ran).symm.trans eq) ▸ ran
    cases read : acquireIterator source state with
    | error error reached =>
      by_cases wrong : error = .notIterable
      · subst error
        exact ⟨_, .notIterable read⟩
      · exact ⟨_, .readError read wrong⟩
    | ok pair _ =>
      obtain ⟨guard, cursor⟩ := pair
      obtain ⟨_, ran⟩ := result_total separator cursor
      exact ⟨_, .cursor read ran⟩

theorem stringJoinAt_finishState (separator : String) (source : Value) (state : State) :
    finishState (stringJoinAt separator source state) = state := by
  have unchanged : finishState (acquireIterator source state) = state := by
    cases source <;> simp [acquireIterator, iterationSource, map_finishState, listElements,
      tupleElements, dictEntries, projectCell_finishState] <;> rfl
  have kept {out : Outcome Value} (ran : StringJoins state separator source out) :
      finishState out = state := by
    cases ran with
    | notIterable read | readError read _ => simpa only [read, finishState] using unchanged
    | @cursor guard cursor reached result read _ =>
      cases result <;> simpa only [read, finishState] using unchanged
  exact kept ((stringJoins_iff_stringJoinAt state separator source _).mpr rfl)

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
