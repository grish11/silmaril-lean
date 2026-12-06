module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.TupleFor.Defs

public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.TupleFor

theorem check_sound {scope : Source.Scope} {depth : Nat} {source : List Source.Stmt}
    (admitted : (check scope depth source).isSome) :
    Checked scope depth source ((check scope depth source).get admitted).val :=
  ((check scope depth source).get admitted).property

theorem Test.eval_both_false {scope : Source.Scope} {value error : Type}
    (read : Operand scope → Except error value) (truth : value → Bool) (integer : value → Option Int)
    (unsupported : error) (left right : Test scope) (stopped : left.eval read truth integer unsupported = .ok false) :
    (Test.both left right).eval read truth integer unsupported = .ok false := by
  rw [Test.eval, stopped]
  rfl

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.TupleFor
