module

import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.StructMember.Thms
meta import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Module.Defs

namespace Silmaril.Wasm.Wax.Full.Resolve.StructMember

private meta def byteField : Target.FieldType Target.TIdx String := ⟨true, .packed .i8⟩

private meta def record (a b : Option String) : Target.SubType Target.TIdx String :=
  { typ := .struct #[(a, byteField), (b, byteField)], supertype := none, final := true }

-- Two identical structs separated by an anonymous array. A third struct reuses
-- the same field name at another offset.
private meta def declarations : List Target.Text.ModuleField :=
  let pair := record none (some "x")
  let arr := { pair with typ := .array byteField }
  [.types #[(some "A", pair), (none, arr)],
   .types #[(some "B", pair), (some "C", record (some "x") none)]]

private meta def run (ds : List Target.Text.ModuleField) (op : Target.TInstr) :=
  (spaces ds).bind fun env => plain env [] op

#guard match run declarations (.structSet (.id "B") (.id "x")) with
  | .ok (.structSet 2 1) => true
  | _ => false

#guard match run declarations (.structGet (some .signed) (.num 3) (.id "x")) with
  | .ok (.structGet (some .signed) 3 0) => true
  | _ => false

#guard match run declarations (.structGet (some .unsigned) (.id "A") (.num 1)) with
  | .ok (.structGet (some .unsigned) 0 1) => true
  | _ => false

-- Numeric resolution alone does not check bounds.
example (env : Env) (i j : Nat) :
    plain env [] (.structSet (.num i) (.num j)) = .ok (.structSet i j) :=
  (set_iff ..).2 ⟨rfl, rfl⟩

#guard (run declarations (.structSet (.num 1) (.id "x"))).toOption.isNone
#guard (run (declarations ++ declarations) (.structSet (.id "B") (.num 1))).toOption.isNone
#guard (run [.types #[(none, record (some "x") (some "x"))]]
  (.structGet none (.num 0) (.id "x"))).toOption.isNone

end Silmaril.Wasm.Wax.Full.Resolve.StructMember
