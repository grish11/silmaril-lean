module

public import Silmaril.Languages.Starlark.Lists.Iteration.Sequential.Defs
import Silmaril.Languages.Starlark.Lists.Iteration.Thms
import Silmaril.Languages.Starlark.Lists.Iteration.Codepoints.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists.Iteration

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.Iteration

theorem sequentialSteps_iff (cursor : SequentialCursor) (out : Option (Value × SequentialCursor)) :
    SequentialSteps cursor out ↔ cursor.advance = out := by
  constructor
  · intro h
    cases h with
    | countedEnd h | countedNext h => simp [SequentialCursor.advance, h]
    | runeEnd h | runeNext h => simp [SequentialCursor.advance, (runeSteps_iff ..).mp h]
  · rintro rfl
    cases cursor with
    | counted cursor =>
      rw [SequentialCursor.advance]
      cases h : cursor.advance with
      | none => exact .countedEnd h
      | some pair => obtain ⟨_, _⟩ := pair; exact .countedNext h
    | runes ordinal cursor =>
      rw [SequentialCursor.advance]
      cases h : cursor.advance with
      | none => exact .runeEnd ((runeSteps_iff ..).mpr h)
      | some pair => obtain ⟨_, _⟩ := pair; exact .runeNext ((runeSteps_iff ..).mpr h)

theorem sequentialExhausted_iff (cursor : SequentialCursor) :
    cursor.exhausted = true ↔ SequentialSteps cursor none := by
  cases cursor with
  | counted cursor =>
    rw [SequentialCursor.exhausted, cursor_exhausted_iff]
    exact ⟨.countedEnd, fun h => by cases h; assumption⟩
  | runes ordinal cursor =>
    simp only [SequentialCursor.exhausted, decide_eq_true_eq]
    refine ⟨fun h => .runeEnd (.exhausted h), ?_⟩
    intro h
    cases h with
    | runeEnd ended => cases ended; assumption

theorem sequential_collect_next {cursor rest : SequentialCursor} {item : Value}
    (step : SequentialSteps cursor (some (item, rest))) : cursor.collect = item :: rest.collect := by
  cases step with
  | countedNext h => exact (cursorCollects_iff_collect ..).mp (.next h ((cursorCollects_iff_collect ..).mpr rfl))
  | runeNext h => exact (runeCollects_iff ..).mp (.next h ((runeCollects_iff ..).mpr rfl))

theorem sequential_rune_width {ordinal : Bool} {cursor : RuneCursor} {result : Value} {rest : SequentialCursor}
    (step : SequentialSteps (.runes ordinal cursor) (some (result, rest))) :
    ∃ offset, cursor.offset < offset ∧ offset ≤ cursor.offset + 4 ∧ offset ≤ cursor.source.size ∧
      rest = .runes ordinal ⟨cursor.source, offset⟩ := by
  cases step with
  | runeNext decoded =>
    cases decoded with
    | scalar _ pref =>
      have bounds {c : Char} (h : RunePrefix cursor c) :
          0 < c.utf8Size ∧ c.utf8Size ≤ 4 ∧ c.utf8Size ≤ cursor.source.size - cursor.offset := by
        obtain ⟨_, bytes⟩ := h
        have lengths := congrArg ByteArray.size bytes
        simp only [ByteArray.size_extract, Nat.min_self, ByteArray.size_append,
          List.size_toByteArray, String.length_utf8EncodeChar] at lengths
        exact ⟨c.utf8Size_pos, c.utf8Size_le_four, by omega⟩
      obtain ⟨positive, upper, fits⟩ := bounds pref
      exact ⟨_, by omega, by omega, by omega, rfl⟩
    | malformed inBounds _ => exact ⟨_, by omega, by omega, by omega, rfl⟩

end Silmaril.Proofs.Languages.Starlark.Lists.Iteration
