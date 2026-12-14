module

meta import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Validate.StructCycle.Defs

namespace Silmaril.Wasm.Wax.Full.Validate.StructCycle

open Binary.Decode.NumericGroups

meta section

private def pre : List Signature := [⟨[.int .i32], []⟩, ⟨[], [.float .f32]⟩]
private def post : List Signature := [⟨[.int .i64], [.float .f64]⟩]

#guard cycle [] [] 2 (by decide) == StructPair.types [] [] 1 0
#guard let gs := cycle pre post 3 (by decide)
       let ts := (TypeEnv.ofGroups gs).types
       gs.length == 4 && ts.size == 6 &&
         ts[2]? == some (StructPair.member 3) && ts[3]? == some (StructPair.member 4) &&
         ts[4]? == some (StructPair.member 2) && ts[5]?.isSome &&
         checkModule { types := gs } false == .ok && checkModule { types := gs } true == .ok

-- Earlier slots and self-edges are checker-valid without forming the cycle.
#guard checkModule { types := types pre post [0, 3, 4] } false == .ok

private def rejected (edges : List Nat) (cd : Bool) : Bool :=
  let gs := types pre post edges
  match checkTypes gs, checkModule { types := gs } cd with
  | .error msg, .invalid reason => msg == reason
  | _, _ => false

-- Slot 5 exists in the suffix. Slot 6 is past the table.
#guard rejected [3, 5, 2] false
#guard rejected [3, 4, 6] true

-- The group straddles the signed heap-index boundary at slot 64.
#guard let ps := List.replicate 63 (⟨[], []⟩ : Signature)
       targets ps.length 3 == [64, 65, 63] &&
         checkModule { types := cycle ps post 3 (by decide) } false == .ok

end
end Silmaril.Wasm.Wax.Full.Validate.StructCycle
