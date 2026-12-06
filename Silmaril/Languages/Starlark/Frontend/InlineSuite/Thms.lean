module

public import Silmaril.Languages.Starlark.Frontend.InlineSuite.Defs
import Silmaril.Proofs.Languages.Starlark.Frontend.InlineSuite

public section

namespace Silmaril.Languages.Starlark.Frontend.InlineSuite

/-- The new logical-line boundary consumes exactly its optional terminator or
reports the offending token; it never consumes the next statement. -/
theorem finishes_iff (input : List Token) (out : Except Diagnostic (List Token)) :
    Finishes input out ↔ finish input = out :=
  Silmaril.Proofs.Languages.Starlark.Frontend.InlineSuite.finishes_iff input out

/-- The parser emits exactly one unchanged located statement, or reports a
small-statement or boundary error. -/
theorem normalizes_iff {α : Type} (parsed : Except Diagnostic (α × List Token))
    (out : Except Diagnostic (List α × List Token)) :
    Normalizes parsed out ↔ normalize parsed = out :=
  Silmaril.Proofs.Languages.Starlark.Frontend.InlineSuite.normalizes_iff parsed out

end Silmaril.Languages.Starlark.Frontend.InlineSuite
