module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringRender.Operational.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.StringQuote.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Languages.Starlark.Lists

private theorem scalar_eq {value : Value} {text : String} (ran : ScalarRenderings value text) :
    scalarRenderText value = some text := by
  cases ran <;> rfl

private theorem scalar_bytes {value : Value} {text : String} (ran : ScalarRenderings value text) :
    value.stringBytes? = none := by
  cases ran <;> rfl

private theorem scalar_of_eq {value : Value} {text : String} (read : scalarRenderText value = some text) :
    ScalarRenderings value text := by
  cases value with
  | scalar scalar =>
    cases scalar with
    | none => cases read; exact .none
    | bool flag => cases read; exact .boolean flag
    | int number => cases read; exact .integer number
    | float => cases read
  | _ => cases read

private theorem render_eq {kind : StringRender} {value : Value} {out : Except Error Value}
    (ran : StringRenders kind value out) : stringRenderQuery kind value = out := by
  cases ran with
  | plain read => simp [stringRenderQuery, read]
  | quoted read rendered =>
    simp [stringRenderQuery, read, (quotesString_iff ..).mp rendered]
  | scalar rendered fits =>
    simp [stringRenderQuery, scalar_bytes rendered, scalar_eq rendered, checkSequenceSize, fits,
      bind, Except.bind, pure, Except.pure]
  | oversizedScalar rendered tooLarge =>
    simp [stringRenderQuery, scalar_bytes rendered, scalar_eq rendered, checkSequenceSize,
      Nat.not_le.mpr tooLarge, bind, Except.bind]
  | excluded noString noScalar =>
    cases read : scalarRenderText value with
    | none => simp [stringRenderQuery, noString, read]
    | some text => exact (noScalar text (scalar_of_eq read)).elim

private theorem render_total (kind : StringRender) (value : Value) : ∃ out, StringRenders kind value out := by
  cases bytes : value.stringBytes? with
  | some input =>
    cases kind with
    | str => exact ⟨_, .plain bytes⟩
    | repr => exact ⟨_, .quoted bytes ((quotesString_iff ..).mpr rfl)⟩
  | none =>
    cases read : scalarRenderText value with
    | none => exact ⟨_, .excluded bytes (fun _ ran => Option.some_ne_none _ ((scalar_eq ran).symm.trans read))⟩
    | some text =>
      have spelling := scalar_of_eq read
      by_cases fits : text.utf8ByteSize ≤ sequenceSizeLimit
      · exact ⟨_, .scalar spelling fits⟩
      · exact ⟨_, .oversizedScalar spelling (Nat.lt_of_not_ge fits)⟩

theorem stringRenders_iff (kind : StringRender) (value : Value) (out : Except Error Value) :
    StringRenders kind value out ↔ stringRenderQuery kind value = out := by
  constructor
  · exact render_eq
  · intro computed
    obtain ⟨_, ran⟩ := render_total kind value
    exact ((render_eq ran).symm.trans computed) ▸ ran

theorem repr_result_isText {value result : Value}
    (checked : stringRenderQuery .repr value = .ok result) : ∃ text, result = .string text := by
  cases source : value.stringBytes? with
  | some bytes =>
    cases rendered : quoteString ⟨bytes⟩ with
    | error => simp [stringRenderQuery, source, rendered, Except.map] at checked
    | ok output =>
      have valid := quoteString_validUTF8 rendered
      simp only [stringRenderQuery, source, rendered, Except.map, Value.ofStringBytes,
        dite_eq_left valid, Except.ok.injEq] at checked
      exact ⟨_, checked.symm⟩
  | none =>
    cases scalar : scalarRenderText value with
    | none => simp [stringRenderQuery, source, scalar] at checked
    | some text =>
      by_cases fits : text.utf8ByteSize ≤ sequenceSizeLimit
      · simp [stringRenderQuery, source, scalar, checkSequenceSize, fits, bind, Except.bind,
          pure, Except.pure] at checked
        exact ⟨text, checked.symm⟩
      · simp [stringRenderQuery, source, scalar, checkSequenceSize, fits, bind, Except.bind] at checked

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
