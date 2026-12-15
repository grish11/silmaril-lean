module

public import Silmaril.Prelude.ByteStruct.Codec.Defs

/-! # Field decoding and projection -/

@[expose] public section

namespace Silmaril.ByteStruct

variable {α : Type} [Blob.Image α]

theorem field_ofRust [Blob.Sized α] (tag : ScalarABI.RustScalar)
    (h : Blob.width α = ABI.size ScalarABI.Target.x86_64SysV tag) :
    @field α _ _ (.ofRust α tag h) = ABI.field ScalarABI.Target.x86_64SysV tag := by
  unfold field ABI.field
  congr 1

variable [Blob.Bytes α] [Blob.Decoder (codec α)]

@[simp] theorem decode_bytes (x : α) : decode? α (Blob.bytes x) = some x :=
  Blob.Decoder.roundtrip (codec := codec α) x

theorem project_of_segment? {s : Span} {b : ByteArray} {x : α}
    (h : Blob.segment? s b = some (Blob.bytes x)) : project? α s b = some x := by
  rw [project?, h, Option.bind_some, decode_bytes]

end Silmaril.ByteStruct
