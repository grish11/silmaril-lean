module

public import Silmaril.Languages.Python.Source.Syntax.Defs
public import Silmaril.Languages.Python.Core.Closure.Class.Prepared.Defs

/-! # A separately checked module-level class body

`LocatedBody` is supplied by the source bridge for a direct module child.
Header evaluation and obtaining the exact dictionary are separate phases. -/

public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.PreparedClass

open Core.Closure.Class.Prepared (Plan Read ordinary readable)

structure LocatedBody where
  declaration : Source.Stmt
  firstLine : Nat

private def read? : Source.Expr → Option Read
  | .integer value => some (.atom (.int value))
  | .boolean value => some (.atom (.bool value))
  | .none_ => some (.atom .none)
  | .text points => (Core.Text.ofPoints? points).map fun text => .atom (.text text)
  | .name name => if readable name then some (.name name) else none
  | _ => none

private def body? : List Source.Stmt → Option (List (String × Read))
  | [] => some []
  | .pass :: rest => body? rest
  | .assignTargets [.name name] value :: rest => do
    if !ordinary name then none else
      return (name, ← read? value) :: (← body? rest)
  | _ => none

/-- Module-level qualname is the declaration name in this restricted
undecorated profile. Pass and scalar assignments need no class cell and
cannot contribute an entry to `__static_attributes__`. The header's
keywords are not interpreted or evaluated by this phase. -/
def check? : LocatedBody → Option Plan
  | ⟨.classDef name [] body [] _, firstLine⟩ => do
    if firstLine == 0 || body.length > 32 then none else
      return ⟨name, firstLine, ← body? body⟩
  | _ => none

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.PreparedClass
