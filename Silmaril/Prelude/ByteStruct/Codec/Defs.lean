module

public import Silmaril.Prelude.ABI.Placement.Defs
public import Silmaril.Prelude.Blob.Bytemuck.Defs
public import Silmaril.Prelude.Blob.Codec.Thms
public import Silmaril.Prelude.Bytes.Digits.Thms
public import Silmaril.Prelude.ScalarABI.Thms

/-! # Integer and byte fields

The image and width belong to the Blob carrier. Default alignment is a
separate choice, taken from the Linux x86-64 Rust table for integer fields.
-/

@[expose] public section

namespace Silmaril

/-- An unsigned 128-bit integer. Construction from a natural wraps modulo `2^128`. -/
structure UInt128 where
  toBitVec : BitVec 128
  deriving DecidableEq, Inhabited, Repr

def UInt128.ofNat (n : Nat) : UInt128 := ⟨BitVec.ofNat 128 n⟩
def UInt128.toNat (x : UInt128) : Nat := x.toBitVec.toNat
instance (n : Nat) : OfNat UInt128 n := ⟨UInt128.ofNat n⟩

/-- A two's complement 128-bit integer. Construction and negation wrap. -/
structure Int128 where
  toBitVec : BitVec 128
  deriving DecidableEq, Inhabited, Repr

def Int128.ofInt (n : Int) : Int128 := ⟨BitVec.ofInt 128 n⟩
def Int128.toInt (x : Int128) : Int := x.toBitVec.toInt
instance (n : Nat) : OfNat Int128 n := ⟨Int128.ofInt n⟩
instance : Neg Int128 := ⟨fun x => ⟨-x.toBitVec⟩⟩

namespace Blob

/-- Both 128-bit interpretations serialize the same bits least significant byte first. -/
def bits128Bytes (x : BitVec 128) : ByteArray := ⟨(KBytes.unpack 16 x.toNat).toArray⟩

instance : Image UInt128 := imageOfBytes (bits128Bytes ∘ UInt128.toBitVec)
instance : Bytes UInt128 := Bytes.ofFn (bits128Bytes ∘ UInt128.toBitVec)
instance : Sized UInt128 := Sized.ofBytes 16 (fun _ => KBytes.length_unpack _ _)

instance : Image Int128 := imageOfBytes (bits128Bytes ∘ Int128.toBitVec)
instance : Bytes Int128 := Bytes.ofFn (bits128Bytes ∘ Int128.toBitVec)
instance : Sized Int128 := Sized.ofBytes 16 (fun _ => KBytes.length_unpack _ _)

instance : Image Int8 := imageOfBytes (uint8Bytes ∘ Int8.toUInt8)
instance : Bytes Int8 := Bytes.ofFn (uint8Bytes ∘ Int8.toUInt8)
instance : Sized Int8 := Sized.ofBytes 1 (fun _ => rfl)

instance : Image Int16 := imageOfBytes (uint16Bytes ∘ Int16.toUInt16)
instance : Bytes Int16 := Bytes.ofFn (uint16Bytes ∘ Int16.toUInt16)
instance : Sized Int16 := Sized.ofBytes 2 (fun _ => rfl)

instance : Image Int32 := imageOfBytes (uint32Bytes ∘ Int32.toUInt32)
instance : Bytes Int32 := Bytes.ofFn (uint32Bytes ∘ Int32.toUInt32)
instance : Sized Int32 := Sized.ofBytes 4 (fun _ => rfl)

instance : Image Int64 := imageOfBytes (uint64Bytes ∘ Int64.toUInt64)
instance : Bytes Int64 := Bytes.ofFn (uint64Bytes ∘ Int64.toUInt64)
instance : Sized Int64 := Sized.ofBytes 8 (fun _ => rfl)

end Blob

namespace ByteStruct

/-- Default placement alignment, also available for variable-length fields. -/
class FieldLayout (α : Type) where
  alignment : Nat
  positive : 0 < alignment

/-- Geometry for a fixed-width field. Its image may include unspecified bytes. -/
def field (α : Type) [Blob.Image α] [Blob.Sized α] [l : FieldLayout α] :
    OffsetSet.Placement.Field :=
  ⟨Blob.width α, l.alignment, l.positive⟩

/-- Adopt the default scalar alignment only after checking the encoded width. -/
@[instance_reducible] def FieldLayout.ofRust (α : Type) [Blob.Image α] [Blob.Sized α]
    (tag : ScalarABI.RustScalar) (_ : Blob.width α = ABI.size ScalarABI.Target.x86_64SysV tag) :
    FieldLayout α :=
  ⟨ABI.alignment ScalarABI.Target.x86_64SysV tag, ABI.alignment_pos _ tag⟩

instance : FieldLayout UInt8 := .ofRust UInt8 (.number .u8) rfl
instance : FieldLayout Int8 := .ofRust Int8 (.number .i8) rfl
instance : FieldLayout UInt16 := .ofRust UInt16 (.number .u16) rfl
instance : FieldLayout Int16 := .ofRust Int16 (.number .i16) rfl
instance : FieldLayout UInt32 := .ofRust UInt32 (.number .u32) rfl
instance : FieldLayout Int32 := .ofRust Int32 (.number .i32) rfl
instance : FieldLayout UInt64 := .ofRust UInt64 (.number .u64) rfl
instance : FieldLayout Int64 := .ofRust Int64 (.number .i64) rfl
instance : FieldLayout UInt128 := .ofRust UInt128 (.number .u128) rfl
instance : FieldLayout Int128 := .ofRust Int128 (.number .i128) rfl

instance : FieldLayout ByteArray := ⟨1, by decide⟩
instance {n : Nat} : FieldLayout (Blob.FixedBytes n) := ⟨1, by decide⟩

/-- Use the carrier's certified executable bytes, independently of any layout. -/
def codec (α : Type) [Blob.Image α] [Blob.Bytes α] : Blob.Codec α := ⟨Blob.bytes⟩

def decode? (α : Type) [Blob.Image α] [Blob.Bytes α] [Blob.Decoder (codec α)]
    (b : ByteArray) : Option α :=
  Blob.Decoder.decode? (codec α) b

/-- Read a checked span, then decode exactly those bytes. -/
def project? (α : Type) [Blob.Image α] [Blob.Bytes α] [Blob.Decoder (codec α)]
    (span : Span) (b : ByteArray) : Option α :=
  (Blob.segment? span b).bind (decode? α)

instance : Blob.Decoder (codec ByteArray) := ⟨some, fun _ => rfl⟩

instance {n : Nat} : Blob.Decoder (codec (Blob.FixedBytes n)) where
  decode? b := if h : b.size = n then some ⟨b, h⟩ else none
  roundtrip x := dite_eq_left x.size_eq

end ByteStruct
end Silmaril
