module

meta import Silmaril.Wasm.Wax.Full.Compile.Validate.StructPair.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs

namespace Silmaril.Wasm.Wax.Full.Validate.StructPair

meta section

open Binary.Decode.NumericGroups

private def pre : List Signature :=
  [⟨[.int .i32, .float .f32], [.int .i64]⟩, ⟨[], []⟩]

private def post : List Signature := [⟨[], [.float .f64]⟩]

-- The empty surroundings put the mutually referring pair at 0 and 1.
#guard checkModule { types := types [] [] 1 0 } false == .ok

-- Here the two structs occupy 2 and 3. Earlier and same-group targets are in scope.
#guard checkModule { types := types pre post 3 2 } true == .ok
#guard checkModule { types := types pre post 0 3 } false == .ok

-- Index 4 exists in the table, but is outside the pair's recursion group.
private def invalid (i j : Nat) : Bool :=
  let gs := types pre post i j
  match checkTypes gs, checkModule { types := gs } false with
  | .error msg, .invalid reason => msg == reason
  | _, _ => false

#guard invalid 4 2
#guard invalid 3 4

end
end Silmaril.Wasm.Wax.Full.Validate.StructPair
