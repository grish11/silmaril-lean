module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.StructPair.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.StructPair

public section

namespace Silmaril.Wasm.Wax.Full.Binary.Decode.NumericGroups

/-- The payload estimate bounds all surrounding vector lengths and the group count. -/
theorem module_counts (pre post : List Signature) (hs : payloadBound pre post < 2 ^ 32) :
    bounded pre ∧ bounded post ∧ pre.length + 1 + post.length < 2 ^ 32 :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.NumericGroups.module_counts pre post hs

/-- The payload fits a u32. The section adds at most six bytes and the file
adds a further eight for the module header. -/
theorem module_sizes (pre post : List Signature) (hs : payloadBound pre post < 2 ^ 32) :
    (typesPayload pre post).length ≤ payloadBound pre post ∧
      (Binary.Decode.frame (1, typesPayload pre post)).length ≤ payloadBound pre post + 6 ∧
      (typesBytes pre post).size ≤ payloadBound pre post + 14 :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.NumericGroups.module_sizes pre post hs

/-- The production writer and extended decoder agree on the canonical types-only
file. The decoded output has default encoding, empty metadata and no extra
sections or findings. The extended module checker accepts with either setting. -/
theorem module_readback (pre post : List Signature) (hs : payloadBound pre post < 2 ^ 32) :
    Binary.moduleBytes (typesModule pre post) = .ok (typesBytes pre post) ∧
      decodeModule (typesBytes pre post) =
        .ok { output := { payload := typesModule pre post }, layout := [(1, none)] } ∧
      ∀ cd, Validate.checkModule (typesModule pre post) cd = .ok :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.NumericGroups.module_readback pre post hs

end Silmaril.Wasm.Wax.Full.Binary.Decode.NumericGroups
