module

meta import Silmaril.Wasm.Wax.Full.Compile.Binary.CoreGrammar.StructPair.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Input.Defs

namespace Silmaril.Wasm.Wax.Full.Binary.Decode.NumericGroups

meta section

private def accepted (pre post : List Signature) : Bool :=
  if hs : payloadBound pre post < 2 ^ 32 then
    match Binary.moduleBytes (typesModule pre post) with
    | .error _ => false
    | .ok b =>
      match Decompile.Input.ofBytes b with
      | .error _ => false
      | .ok v => v.module.types == (coreModule pre post hs).types && v.type == ⟨[], []⟩
  else false

#guard accepted [] []

-- The two absolute indices straddle the signed LEB128 boundary at 64.
-- The group count is 128, while the flattened table has 129 entries.
#guard accepted (List.replicate 63 ⟨[.int .i32], []⟩) (List.replicate 64 ⟨[], [.float .f64]⟩)

end
end Silmaril.Wasm.Wax.Full.Binary.Decode.NumericGroups
