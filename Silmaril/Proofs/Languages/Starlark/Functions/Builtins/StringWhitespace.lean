module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringWhitespace.Operational.Defs
import Init.Data.String.Lemmas.Pattern.TakeDrop.Pred

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Languages.Starlark.Lists

private theorem scan_eq {chars : List Char} {flag : Bool} (ran : SpaceScans chars flag) :
    (chars.all fun c => decide (IsSplitSpace c)) = flag := by
  induction ran with
  | done => rfl
  | nonspace ruledOut => simp [List.all_cons, ruledOut]
  | space accepted _ ih => simp [List.all_cons, accepted, ih]

private theorem scans_all (chars : List Char) :
    SpaceScans chars (chars.all fun c => decide (IsSplitSpace c)) := by
  induction chars with
  | nil => exact .done
  | cons c rest ih =>
    by_cases accepted : IsSplitSpace c
    · simpa [List.all_cons, accepted] using SpaceScans.space accepted ih
    · simpa [List.all_cons, accepted] using SpaceScans.nonspace (rest := rest) accepted

theorem stringSpaceTests_iff_stringIsSpace (state : State) (text : String) (out : Outcome Value) :
    StringSpaceTests state text out ↔ .ok (.scalar (.bool (stringIsSpace text))) state = out := by
  constructor
  · intro ran
    cases ran with
    | empty isEmpty => simp [isEmpty, stringIsSpace]
    | scanned nonempty scan =>
      simp [stringIsSpace, String.isEmpty_eq_false_iff.mpr nonempty, scan_eq scan]
  · intro eq
    subst out
    by_cases empty : text = ""
    · subst text
      exact .empty rfl
    · unfold stringIsSpace
      rw [String.isEmpty_eq_false_iff.mpr empty, String.all_prop_eq]
      exact .scanned empty (scans_all text.toList)

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
