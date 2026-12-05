module

public import Silmaril.Wasm.Wax.Full.Fragment.Parse.Defs
public import Silmaril.Wasm.Wax.Full.Fragment.Thms

@[expose] public section

/-! # Parser commutation for the Wax Core Fragment: theorems

* `checkParserAgrees_sound` and `checkParserComplete_sound`: the per-source checkers are
  sound, so every source on which they return `true` is a proved instance of the commutation.
* `parserSound_iff`: `ParserSound Full.parseString`, the statement in `Fragment.Thms`, is
  exactly `ParserAgreesOn` at every source. It stays a definition: the universal statement is
  not proved.
-/

namespace Silmaril.Wasm.Wax.Full.Fragment

open Silmaril.Wasm

theorem checkParserAgrees_sound {s : String} (h : checkParserAgrees s = true) :
    ParserAgreesOn s := by
  intro m hm
  simp only [checkParserAgrees, hm] at h
  split at h
  · next y hy => exact ⟨y, hy, of_decide_eq_true h⟩
  · simp at h

theorem checkParserComplete_sound {s : String} (h : checkParserComplete s = true) :
    ParserCompleteOn s := by
  intro y x hy hx
  simp only [checkParserComplete, hy, hx] at h
  split at h
  · next m hm => exact ⟨m, hm, of_decide_eq_true h⟩
  · simp at h

/-- The universal parser law is the pointwise one at every source. -/
theorem parserSound_iff : ParserSound Full.parseString ↔ ∀ s, ParserAgreesOn s := Iff.rfl

/-- On a source where the checker succeeds, the full parse retracts to the fragment's parse,
and after location erasure it is the inclusion of that parse. -/
theorem parse_commutes_of_check (l : Loc) {s : String} {m : Wax.Module}
    (h : checkParserAgrees s = true) (hm : Wax.parseString s = .ok m) :
    ∃ y, Full.parseString s = .ok y ∧ retractModule y = some (normModule m) ∧
      relocModule l y = embedModule l m := by
  obtain ⟨y, hy, hr⟩ := checkParserAgrees_sound h m hm
  refine ⟨y, hy, hr, ?_⟩
  rw [relocModule_of_retractModule l hr, embedModule_normModule]

end Silmaril.Wasm.Wax.Full.Fragment
