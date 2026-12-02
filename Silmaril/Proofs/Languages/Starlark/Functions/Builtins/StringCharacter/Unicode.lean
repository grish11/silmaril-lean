module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringCharacter.Unicode.Tables
import Init.Omega

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Functions.Builtins

private theorem covered_bounds {ranges : ScalarRanges} {lower upper code : Nat}
    (wf : ranges.WellFormed lower upper) (covered : ranges.Covers code) : lower ≤ code ∧ code < upper := by
  induction ranges generalizing lower upper with
  | empty => exact covered.elim
  | node first last left right leftIH rightIH =>
    rcases wf with ⟨lowerBound, ordered, upperBound, leftWF, rightWF⟩
    rcases covered with here | onLeft | onRight
    · omega
    · have bounds := leftIH leftWF onLeft
      omega
    · have bounds := rightIH rightWF onRight
      omega

private theorem contains_iff_covers {ranges : ScalarRanges} {lower upper : Nat}
    (wf : ranges.WellFormed lower upper) (code : Nat) : ranges.contains code = true ↔ ranges.Covers code := by
  induction ranges generalizing lower upper with
  | empty => simp [ScalarRanges.contains, ScalarRanges.Covers]
  | node first last left right leftIH rightIH =>
    rcases wf with ⟨_, ordered, _, leftWF, rightWF⟩
    change (if code < first then left.contains code else if last < code then right.contains code else true) = true ↔
      (first ≤ code ∧ code ≤ last) ∨ left.Covers code ∨ right.Covers code
    by_cases before : code < first
    · rw [ite_eq_left before, leftIH leftWF]
      refine ⟨fun covered => .inr (.inl covered), ?_⟩
      rintro (here | onLeft | onRight)
      · omega
      · exact onLeft
      · have bounds := covered_bounds rightWF onRight
        omega
    · rw [ite_eq_right before]
      by_cases after : last < code
      · rw [ite_eq_left after, rightIH rightWF]
        refine ⟨fun covered => .inr (.inr covered), ?_⟩
        rintro (here | onLeft | onRight)
        · omega
        · have bounds := covered_bounds leftWF onLeft
          omega
        · exact onRight
      · exact ⟨fun _ => .inl (by omega), fun _ => ite_eq_right after⟩

private theorem letter_wellFormed : unicodeLetterRanges.WellFormed 0 0x110000 := by decide

private theorem digit_wellFormed : unicodeDecimalDigitRanges.WellFormed 0 0x110000 := by decide

theorem unicodeLetter_contains (code : Nat) :
    unicodeLetterRanges.contains code = true ↔ unicodeLetterRanges.Covers code :=
  contains_iff_covers letter_wellFormed code

theorem unicodeDecimalDigit_contains (code : Nat) :
    unicodeDecimalDigitRanges.contains code = true ↔ unicodeDecimalDigitRanges.Covers code :=
  contains_iff_covers digit_wellFormed code

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
