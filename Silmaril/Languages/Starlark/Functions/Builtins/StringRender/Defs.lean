module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringQuote.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

/-- The scalar spellings shared by stock conversion and format fields. -/
def scalarRenderText : Lists.Value → Option String
  | .scalar .none => some "None"
  | .scalar (.bool flag) => some (if flag then "True" else "False")
  | .scalar (.int number) => some (toString number)
  | _ => none

/-- Quoting produces bounded output. Plain conversion returns a string
operand as-is, including raw-byte Starlark strings. -/
def stringRenderQuery (kind : StringRender) (value : Lists.Value) : Except Error Lists.Value :=
  match value.stringBytes? with
  | some bytes =>
    match kind with
    | .repr => (quoteString ⟨bytes⟩).map Lists.Value.ofStringBytes
    | .str => .ok value
  | none =>
    match scalarRenderText value with
    | some text => do
      checkSequenceSize text.utf8ByteSize
      return .string text
    | none => .error (.builtinType (.stringRender kind) value)

def stringRenderAt (kind : StringRender) (value : Lists.Value) : Meaning Lists.Value :=
  fromExcept (stringRenderQuery kind value)

end Silmaril.Languages.Starlark.Functions.Builtins
