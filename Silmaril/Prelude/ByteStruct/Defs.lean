module

public import Silmaril.Prelude.ByteStruct.Codec.Thms
public import Silmaril.Prelude.CLayout.Thms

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

namespace Silmaril.CLayout

variable {ι A : Type} {n : Nat}

/-- Size and effective alignment of descendants in declaration order.
An array needs one element description since every element uses the same stride. -/
def Ty.innerStorage (t : Ty ι) (abi : A) [ABI.Aligned abi ι] : List (Nat × Nat) :=
  match t with
  | .leaf _ => []
  | .array elem _ => (elem.field abi).toPair :: elem.innerStorage abi
  | .record _ packed _ fs =>
    (List.ofFn fun i =>
      (effective packed ((fs i).field abi)).toPair :: (fs i).innerStorage abi).flatten

/-- Compare on the same record across two ABIs before reusing its field encoders.
Direct fields may move. Their widths and all internal placements are observed.
This checks geometry only and assumes the codecs implement the starting geometry. -/
def Record.fieldStorage (r : Record ι n) (abi : A) [ABI.Aligned abi ι] :
    List (Nat × List (Nat × Nat)) :=
  List.ofFn fun i => (((r.members i).field abi).size, (r.members i).innerStorage abi)

end Silmaril.CLayout
