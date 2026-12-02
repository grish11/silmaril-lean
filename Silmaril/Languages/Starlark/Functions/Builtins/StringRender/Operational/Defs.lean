module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringRender.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringQuote.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

inductive ScalarRenderings : Lists.Value → String → Prop where
  | none : ScalarRenderings (.scalar .none) "None"
  | boolean (flag : Bool) : ScalarRenderings (.scalar (.bool flag)) (if flag then "True" else "False")
  | integer (number : Int) : ScalarRenderings (.scalar (.int number)) (toString number)

inductive StringRenders : StringRender → Lists.Value → Except Error Lists.Value → Prop where
  | plain {value : Lists.Value} {bytes : Array UInt8} :
      value.stringBytes? = some bytes → StringRenders .str value (.ok value)
  | quoted {value : Lists.Value} {bytes : Array UInt8} {out : Except Error (Array UInt8)} :
      value.stringBytes? = some bytes → QuotesString ⟨bytes⟩ out →
      StringRenders .repr value (out.map Lists.Value.ofStringBytes)
  | scalar {kind : StringRender} {value : Lists.Value} {text : String} :
      ScalarRenderings value text → text.utf8ByteSize ≤ sequenceSizeLimit →
      StringRenders kind value (.ok (.string text))
  | oversizedScalar {kind : StringRender} {value : Lists.Value} {text : String} :
      ScalarRenderings value text → sequenceSizeLimit < text.utf8ByteSize →
      StringRenders kind value (.error (.sequenceSizeLimit text.utf8ByteSize))
  | excluded {kind : StringRender} {value : Lists.Value} :
      value.stringBytes? = none → (∀ text, ¬ ScalarRenderings value text) →
      StringRenders kind value (.error (.builtinType (.stringRender kind) value))

end Silmaril.Languages.Starlark.Functions.Builtins
