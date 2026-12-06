module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
public import Silmaril.Languages.Starlark.Frontend.Lexer.Quoted.Thms

public section

namespace Silmaril.Languages.Starlark.Frontend.Module

/-- A decoded ordinary literal retains its source span and delivers exactly
its checked text to the existing string lowerer, with no call sites. -/
theorem lowersDecodedString {raw : Bool} {body : List Char} {text : String} (span : Span)
    (read : Quoted.Decodes raw body (.ok text)) :
    decodedToken raw body span = .ok ⟨.decodedString text, span⟩ ∧
    (⟨.decodedString text, span⟩ : Token).stringOperand? = some (.string span text) ∧
    lowerOperand (.string span text) = .ok { expression := .string text } := by
  refine ⟨?_, rfl, ?_⟩
  · simp only [decodedToken, (Quoted.decode_iff ..).mp read]
  · exact lowerOperand_string span text

/-- A failed body decoder cannot emit any prefix of the literal. -/
theorem rejectsDecodedString {raw : Bool} {body : List Char} {error : Quoted.EscapeError} (span : Span)
    (read : Quoted.Decodes raw body (.error error)) :
    decodedToken raw body span = .error ⟨.invalidQuotedEscape error, span⟩ := by
  simp only [decodedToken, (Quoted.decode_iff ..).mp read]

end Silmaril.Languages.Starlark.Frontend.Module
