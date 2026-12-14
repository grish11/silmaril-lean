module

meta import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.StructPair.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs

namespace Silmaril.Wasm.Wax.Full.Binary.Decode.NumericGroups

meta section

private def roundtrip (pre post : List Signature) : Bool :=
  let m := typesModule pre post
  let b := typesBytes pre post
  match Binary.moduleBytes m, decodeModule b with
  | .ok written, .ok d =>
    written.data == b.data && d.output.payload.types == m.types && d.output.metadata == {} &&
      d.layout == [(1, none)] && d.extras.isEmpty && d.outside.isEmpty && d.normalized.isEmpty &&
      Validate.checkModule d.output.payload false == .ok
  | _, _ => false

#guard (typesBytes [] []).data.toList ==
  header ++ [1, 13, 1, 0x4e, 2, 0x5f, 1, 0x63, 1, 0, 0x5f, 1, 0x63, 0, 0]
#guard roundtrip [] []

-- 128 groups, 129 type indices. The first field targets index 64, which takes
-- two signed LEB128 bytes. The second targets 63, which takes only one.
private def pre : List Signature := List.replicate 63 ⟨[.int .i32], []⟩
private def post : List Signature := List.replicate 64 ⟨[], [.float .f64]⟩

#guard (typesBytes pre post).size == 534
#guard ((typesBytes pre post).data.toList.drop 8).take 5 == [1, 0x8b, 4, 0x80, 1]
#guard ((typesBytes pre post).data.toList.drop 265).take 13 ==
  [0x4e, 2, 0x5f, 1, 0x63, 0xc0, 0, 0, 0x5f, 1, 0x63, 63, 0]
#guard roundtrip pre post

end
end Silmaril.Wasm.Wax.Full.Binary.Decode.NumericGroups
