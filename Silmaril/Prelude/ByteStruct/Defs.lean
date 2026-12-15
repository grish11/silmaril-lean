module

public import Silmaril.Prelude.ByteStruct.Codec.Thms
public import Silmaril.Prelude.CLayout.Thms
public import Silmaril.Prelude.StructLayout.Thms

/-! # Byte carriers for C layout IDs -/

@[expose] public section

namespace Silmaril.ByteStruct

open CLayout ScalarABI

/-- Evidence for a polymorphic C field. Concrete widths can also agree by reduction. -/
class CWidth {A : Type} (abi : A) [ABI.Aligned abi CScalar] (T : Type)
    [HasType T] [Blob.Image T] [Blob.Sized T] : Prop where
  width_eq : Blob.width T = ABI.size abi (HasType.ty T)

variable (t : Target)

instance : CWidth t UInt8 := ⟨rfl⟩
instance : CWidth t Int8 := ⟨rfl⟩
instance : CWidth t UInt16 := ⟨rfl⟩
instance : CWidth t Int16 := ⟨rfl⟩
instance : CWidth t UInt32 := ⟨rfl⟩
instance : CWidth t Int32 := ⟨rfl⟩
instance : CWidth t UInt64 := ⟨by cases t <;> rfl⟩
instance : CWidth t Int64 := ⟨by cases t <;> rfl⟩

/- Relabel the carrier without converting values or resizing its representation. -/
variable {rank : CScalar} {T : Type} [Blob.Image T]

instance : Blob.Image (Ranked rank T) := ⟨fun x => Blob.IsImage x.value⟩

instance [Blob.Sized T] : Blob.Sized (Ranked rank T) :=
  ⟨Blob.width T, fun x => ⟨(Blob.Sized.inhabitedImage x.value).exists_image⟩, fun h => Blob.Sized.size_eq h⟩

instance [Blob.Bytes T] : Blob.Bytes (Ranked rank T) :=
  ⟨fun x => Blob.bytes x.value, fun x => ⟨(Blob.Bytes.spec x.value).mem, (Blob.Bytes.spec x.value).only⟩⟩

instance [Blob.Bytes T] [Blob.Decoder (codec T)] : Blob.Decoder (codec (Ranked rank T)) where
  decode? b := (decode? T b).map Ranked.mk
  roundtrip x := congrArg (Option.map Ranked.mk) (decode_bytes x.value)

end Silmaril.ByteStruct
