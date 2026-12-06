module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
public import Silmaril.Languages.Starlark.Frontend.Lexer.Quoted.Bytes.Thms
public import Silmaril.Languages.Starlark.Lists.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module

open Functions.Lowering

/-- Binary decoding preserves the span and cannot produce a string operand. -/
theorem lowersDecodedBytes {raw : Bool} {body : List Char} {payload : Array UInt8}
    (span : Span) (opening : Position) (read : Quoted.DecodesBytes raw body (.ok payload)) :
    decodedBytesToken raw body span opening = .ok ⟨.decodedBytes payload, span⟩ ∧
    (⟨.decodedBytes payload, span⟩ : Token).stringOperand? = none ∧
    (⟨.decodedBytes payload, span⟩ : Token).bytesOperand? = some (.bytes span payload) ∧
    lowerOperand (.bytes span payload) = .ok { expression := .bytes payload } :=
  ⟨by simp [decodedBytesToken, (Quoted.decodesBytes_iff ..).mp read], rfl, rfl, lowerOperand_bytes span payload⟩

/-- A body fault emits no token; the diagnostic starts at the opening quote. -/
theorem rejectsDecodedBytes {raw : Bool} {body : List Char} {error : Quoted.EscapeError}
    (span : Span) (opening : Position) (read : Quoted.DecodesBytes raw body (.error error)) :
    decodedBytesToken raw body span opening = .error ⟨.invalidQuotedEscape error, ⟨opening, span.stop⟩⟩ := by
  simp [decodedBytesToken, (Quoted.decodesBytes_iff ..).mp read]

/-- A binary literal reads neither bindings nor heap and allocates nothing. -/
theorem resolvedBytes_exact (context : Resolve.Context) (payload : Array UInt8)
    (reads : List Binding) (state : Lists.State) :
    Resolve.resolveExpr context (.bytes payload) reads = .ok (.atom (.bytes payload), reads) ∧
    Lists.Eval state (.bytes payload) (.ok (.bytes payload) state) := by
  refine ⟨?_, .bytes⟩
  simp only [Resolve.resolveExpr]; rfl

end Silmaril.Languages.Starlark.Frontend.Module
