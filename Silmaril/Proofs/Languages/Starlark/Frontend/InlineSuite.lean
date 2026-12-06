module

public import Silmaril.Languages.Starlark.Frontend.InlineSuite.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Frontend.InlineSuite

open Silmaril.Languages.Starlark.Frontend
open Silmaril.Languages.Starlark.Frontend.InlineSuite

private theorem lineTail_iff (input rest : List Token) : EndsLine input rest ↔ lineTail input = some rest := by
  constructor
  · intro h
    cases h with
    | empty => rfl
    | newline h | eof h => simp [lineTail, h]
  · cases input with
    | nil => simp [lineTail]; rintro rfl; exact .empty
    | cons token suffix =>
      cases h : token.kind <;> simp [lineTail, h] <;> rintro rfl
      · exact .newline h
      · exact .eof h

private theorem missing_iff (input : List Token) : (¬ ∃ tail, EndsLine input tail) ↔ lineTail input = none := by
  simp only [lineTail_iff]
  cases lineTail input <;> simp

theorem finishes_iff (input : List Token) (out : Except Diagnostic (List Token)) :
    Finishes input out ↔ finish input = out := by
  constructor
  · intro h
    cases h with
    | line h =>
      cases h with
      | empty => rfl
      | newline h | eof h => simp [finish, lineTail, h, orDiagnostic]
    | trailing semi h => simp [finish, semi, (lineTail_iff _ _).mp h, orDiagnostic]
    | extra semi h => simp [finish, semi, (missing_iff _).mp h, orDiagnostic]
    | expected notSemi h => simp [finish, notSemi, (missing_iff _).mp h, orDiagnostic]
  · rintro rfl
    cases input with
    | nil => exact .line .empty
    | cons token rest =>
      by_cases semi : token.kind = .symbol ";"
      · simp only [finish, semi, ite_true]
        cases h : lineTail rest with
        | none => exact .extra semi ((missing_iff _).mpr h)
        | some tail => exact .trailing semi ((lineTail_iff _ _).mpr h)
      · simp only [finish, semi, ite_false]
        cases h : lineTail (token :: rest) with
        | none => exact .expected semi ((missing_iff _).mpr h)
        | some tail => exact .line ((lineTail_iff _ _).mpr h)

theorem normalizes_iff {α : Type} (parsed : Except Diagnostic (α × List Token))
    (out : Except Diagnostic (List α × List Token)) :
    Normalizes parsed out ↔ normalize parsed = out := by
  constructor
  · intro h
    cases h with
    | smallError => rfl
    | endError h | single h => simp [normalize, (finishes_iff _ _).mp h, bind, Except.bind, pure, Except.pure]
  · rintro rfl
    cases parsed with
    | error => exact .smallError
    | ok parsed =>
      obtain ⟨stmt, suffix⟩ := parsed
      cases h : finish suffix with
      | error error =>
        simpa [normalize, h, bind, Except.bind, pure, Except.pure] using
          (Normalizes.endError (statement := stmt) ((finishes_iff _ _).mpr h))
      | ok tail =>
        simpa [normalize, h, bind, Except.bind, pure, Except.pure] using
          (Normalizes.single (statement := stmt) ((finishes_iff _ _).mpr h))

end Silmaril.Proofs.Languages.Starlark.Frontend.InlineSuite
