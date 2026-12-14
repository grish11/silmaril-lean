module

meta import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.NumericDefs

namespace Silmaril.Wasm.Wax.Full.Binary.Decode

meta section

open NumericGroups

-- The middle group occupies type indices 1 and 2, but counts as one group.
private def node (i : Nat) : Target.BSubType :=
  { typ := .struct #[(none, ⟨false, .value (.ref ⟨true, .type i⟩)⟩)],
    supertype := none, final := true }

private def groups : List Target.BRecType :=
  [single ⟨List.replicate 108 (.int .i32), []⟩,
   #[(none, node 2), (none, node 1)],
   single ⟨[], [.float .f64]⟩]

-- Literal bytes independent of the writer. At 128 bytes the size needs two octets.
private def payload : List UInt8 :=
  [3, 0x60, 108] ++ List.replicate 108 0x7f ++
    [0, 0x4e, 2, 0x5f, 1, 0x63, 2, 0, 0x5f, 1, 0x63, 1, 0, 0x60, 0, 1, 0x7c]

private def wire : List UInt8 := header ++ [1, 0x80, 1] ++ payload

#guard payload.length == 128
#guard ((Binary.moduleBytes { types := groups }).toOption.map (·.data.toList)) == some wire
#guard (splitModule (wire ++ [2, 1, 0])).toOption ==
  some [⟨1, 8, 11, payload⟩, ⟨2, 139, 141, [0]⟩]
#guard match splitModule (wire ++ [2, 0x80]) with
  | .error ⟨140, .unexpectedEnd "section size"⟩ => true
  | _ => false
#guard match decodeModule ⟨wire.toArray⟩ with
  | .ok d => d.output.payload.types == groups && d.output.metadata == {} && d.normalized.isEmpty
  | .error _ => false

end
end Silmaril.Wasm.Wax.Full.Binary.Decode
