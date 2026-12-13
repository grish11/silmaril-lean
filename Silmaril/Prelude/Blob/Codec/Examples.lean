module

import Silmaril.Prelude.Blob.Codec.Thms

namespace Silmaril.Blob

private def flag : Codec Bool := ⟨fun b => if b then ⟨#[1]⟩ else ⟨#[0]⟩⟩

local instance : Decoder flag where
  decode? bs := if bs = flag.encode true then some true
    else if bs = flag.encode false then some false else none
  roundtrip b := by cases b <;> decide

example (b : Bool) : Decoder.decode? flag (bytes (flag.pack b)) = some b :=
  Serialize.decode (flag.serialize_pack b)

example : Decoder.decode? flag ByteArray.empty = none := by decide

-- Another policy for the same source can be lossy.
private def discard : Codec Bool := ⟨fun _ => ByteArray.empty⟩

example : ¬ Nonempty (Decoder discard) := fun ⟨d⟩ =>
  letI := d
  Bool.noConfusion (Decoder.encode_injective (codec := discard) (a₁ := true) (a₂ := false) rfl)

end Silmaril.Blob
