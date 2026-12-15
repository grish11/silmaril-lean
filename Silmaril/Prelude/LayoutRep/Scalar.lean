module

public import Silmaril.Prelude.LayoutRep.Thms
public import Silmaril.Prelude.ByteStruct.Codec.Thms

/-! # Little-endian fixed-width integer images on x86 targets -/

@[expose] public section

namespace Silmaril

open ScalarABI

instance (t : Target) : HasLayoutIn t UInt128 := ⟨ABI.field t (RustScalar.number .u128)⟩
instance (t : Target) : HasLayoutIn t Int128 := ⟨ABI.field t (RustScalar.number .i128)⟩

namespace LayoutRep

variable {T : Type} [Blob.Image T] [Blob.Bytes T] [Blob.Sized T]

/-- Use the existing integer codec only at its certified width. -/
class IntegerWidth (t : Target) (T : Type) [HasLayoutIn t T] [Blob.Image T]
    [Blob.Bytes T] [Blob.Sized T] [ByteStruct.IntegerLE T] : Prop where
  eq : Blob.width T = (layoutIn t T).size

variable (t : Target)

instance : IntegerWidth t UInt8 := ⟨rfl⟩
instance : IntegerWidth t Int8 := ⟨rfl⟩
instance : IntegerWidth t UInt16 := ⟨rfl⟩
instance : IntegerWidth t Int16 := ⟨rfl⟩
instance : IntegerWidth t UInt32 := ⟨rfl⟩
instance : IntegerWidth t Int32 := ⟨rfl⟩
instance : IntegerWidth t UInt64 := ⟨by cases t <;> rfl⟩
instance : IntegerWidth t Int64 := ⟨by cases t <;> rfl⟩
instance : IntegerWidth t UInt128 := ⟨rfl⟩
instance : IntegerWidth t Int128 := ⟨rfl⟩

variable [ByteStruct.IntegerLE T]

section Profile
variable [HasLayoutIn t T] [IntegerWidth t T]

theorem integer_size (x : T) : (Blob.bytes x).size = (layoutIn t T).size :=
  (Blob.bytes_size x).trans (IntegerWidth.eq (t := t))

instance : HasLayoutRepIn t T := ⟨.ofBytes _ Blob.bytes (integer_size t)⟩
instance : Selector (layoutRepIn t T) := ⟨Blob.bytes, fun _ => rfl⟩

theorem integer_noPadding : (layoutRepIn t T).NoPadding :=
  Model.ofBytes_noPadding _ _ (integer_size t)
end Profile

variable [HasLayoutIn Target.x86_64SysV T] [IntegerWidth Target.x86_64SysV T]

instance : HasLayoutRep T := ⟨layoutRepIn Target.x86_64SysV T⟩
instance : HasPackedLayout T := .ofDefault (integer_noPadding Target.x86_64SysV)
instance : Selector (layoutRep T) := ⟨Blob.bytes, fun _ => rfl⟩
instance : Selector (HasPackedLayout.model (T := T)) := ⟨Blob.bytes, fun _ => rfl⟩
instance : IsPacked T := ⟨rfl, fun _ _ => Iff.rfl⟩

end LayoutRep

end Silmaril
