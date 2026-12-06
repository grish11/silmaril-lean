module

public import Silmaril.Languages.Starlark.Frontend.Lexer.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Frontend.InlineSuite

/-- Consume a logical newline but leave EOF for the enclosing parser. -/
def lineTail : List Token → Option (List Token)
  | [] => some []
  | token :: rest =>
    match token.kind with
    | .newline => some rest
    | .eof => some (token :: rest)
    | _ => none

def orDiagnostic (tail : Option (List Token)) (diagnostic : Diagnostic) : Except Diagnostic (List Token) :=
  match tail with | some rest => .ok rest | none => .error diagnostic

/-- The token suffix after one parsed small statement. A single optional
trailing semicolon is allowed but may not introduce another statement. -/
def finish : List Token → Except Diagnostic (List Token)
  | [] => .ok []
  | token :: rest =>
    if token.kind = .symbol ";" then
      orDiagnostic (lineTail rest) ⟨.unsupported .inlineSuite, token.span⟩
    else
      orDiagnostic (lineTail (token :: rest)) ⟨.expected "end of line after an inline definition body", token.span⟩

inductive EndsLine : List Token → List Token → Prop where
  | empty : EndsLine [] []
  | newline {token : Token} {rest : List Token} : token.kind = .newline → EndsLine (token :: rest) rest
  | eof {token : Token} {rest : List Token} : token.kind = .eof → EndsLine (token :: rest) (token :: rest)

/-- Independent boundary rules over the suffix left by the small-statement
parser. No rule consumes indentation or admits a second body statement. -/
inductive Finishes : List Token → Except Diagnostic (List Token) → Prop where
  | line {input rest} : EndsLine input rest → Finishes input (.ok rest)
  | trailing {token rest tail} : token.kind = .symbol ";" → EndsLine rest tail →
      Finishes (token :: rest) (.ok tail)
  | extra {token rest} : token.kind = .symbol ";" → (¬ ∃ tail, EndsLine rest tail) →
      Finishes (token :: rest) (.error ⟨.unsupported .inlineSuite, token.span⟩)
  | expected {token rest} : token.kind ≠ .symbol ";" → (¬ ∃ tail, EndsLine (token :: rest) tail) →
      Finishes (token :: rest) (.error ⟨.expected "end of line after an inline definition body", token.span⟩)

/-- Package the one existing small statement without extending its syntax. -/
def normalize {α : Type} (parsed : Except Diagnostic (α × List Token)) :
    Except Diagnostic (List α × List Token) := do
  let (statement, suffix) ← parsed
  return ([statement], ← finish suffix)

inductive Normalizes {α : Type} : Except Diagnostic (α × List Token) →
    Except Diagnostic (List α × List Token) → Prop where
  | smallError {error} : Normalizes (.error error) (.error error)
  | endError {statement suffix error} : Finishes suffix (.error error) →
      Normalizes (.ok (statement, suffix)) (.error error)
  | single {statement suffix tail} : Finishes suffix (.ok tail) →
      Normalizes (.ok (statement, suffix)) (.ok ([statement], tail))

end Silmaril.Languages.Starlark.Frontend.InlineSuite
