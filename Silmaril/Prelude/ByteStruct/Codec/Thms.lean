module

public import Silmaril.Prelude.ByteStruct.Codec.Defs
import Silmaril.Proofs.Prelude.ByteStruct.Codec.Integer
import Init.Data.UInt.Bitwise

/-! # Field decoding and projection -/

@[expose] public section

namespace Silmaril

@[simp] theorem UInt128.toNat_ofNat (n : Nat) : (UInt128.ofNat n).toNat = n % 2 ^ 128 :=
  BitVec.toNat_ofNat n 128

@[simp] theorem UInt128.ofNat_toNat (x : UInt128) : UInt128.ofNat x.toNat = x := by
  simp [UInt128.ofNat, UInt128.toNat]

@[simp] theorem Int128.toInt_ofInt (n : Int) : (Int128.ofInt n).toInt = n.bmod (2 ^ 128) :=
  BitVec.toInt_ofInt n

@[simp] theorem Int128.ofInt_toInt (x : Int128) : Int128.ofInt x.toInt = x :=
  congrArg Int128.mk BitVec.ofInt_toInt

namespace ByteStruct

universe u v
variable {α : Type u} [Blob.Image α]

theorem fieldAt_ofRust {P : Type v} (profile : P) [ABI.Aligned profile ScalarABI.RustScalar]
    [Blob.Sized α] (tag : ScalarABI.RustScalar) (h : Blob.width α = ABI.size profile tag) :
    @fieldAt _ profile α _ _ (.ofRust profile α tag h) = ABI.field profile tag := by
  unfold fieldAt ABI.field
  congr 1

section
variable [Blob.Bytes α] [Blob.Decoder (codec α)]

@[simp] theorem decode_bytes (x : α) : decode? α (Blob.bytes x) = some x :=
  Blob.Decoder.roundtrip (codec := codec α) x

theorem project_of_segment? {s : Span} {b : ByteArray} {x : α}
    (h : Blob.segment? s b = some (Blob.bytes x)) : project? α s b = some x := by
  rw [project?, h, Option.bind_some, decode_bytes]

/-- A relational projection from any concrete source yields the typed field. -/
theorem project_of_readBoth {S : Type v} [Blob.Image S] [Blob.Bytes S]
    {s : Span} {src : S} {x : α} (h : Blob.ReadBoth (Blob.segment s) src x) :
    project? α s (Blob.bytes src) = some x :=
  project_of_segment? ((Blob.readBoth_segment_iff s src x).mp h)

end

@[simp] theorem project_byteArray (s : Span) (b : ByteArray) :
    project? ByteArray s b = Blob.segment? s b := by
  change (Blob.segment? s b).bind some = _
  simp

namespace IntegerLE

variable [Blob.Bytes α] [Blob.Sized α] [IntegerLE α]

theorem read_bytes (x : α) : read? α (Blob.bytes x) = some x :=
  Proofs.Prelude.ByteStruct.Codec.read_bytes x

instance decoder : Blob.Decoder (codec α) where
  decode? := read? α
  roundtrip := read_bytes

/-- All and only exact-width inputs are accepted. -/
theorem decode_eq_none (b : ByteArray) : decode? α b = none ↔ b.size ≠ Blob.width α := by
  change read? α b = none ↔ _
  simp [read?]

/-- Accepted byte patterns are reproduced exactly. -/
theorem decode_eq_some (b : ByteArray) (x : α) : decode? α b = some x ↔ Blob.bytes x = b :=
  ⟨Proofs.Prelude.ByteStruct.Codec.bytes_of_read, fun h => h ▸ decode_bytes x⟩

theorem project_eq_some (s : Span) (b : ByteArray) (x : α) :
    project? α s b = some x ↔ Blob.segment? s b = some (Blob.bytes x) := by
  simp [project?, Option.bind_eq_some_iff, decode_eq_some]

end IntegerLE

instance : IntegerLE UInt8 where
  bits := UInt8.toBitVec
  ofBits := UInt8.ofBitVec
  ofBits_bits _ := rfl
  bits_ofBits _ := rfl
  bytes_eq x := by change [x] = [UInt8.ofNat x.toNat]; simp

instance : IntegerLE Int8 where
  bits := Int8.toBitVec
  ofBits := Int8.ofBitVec
  ofBits_bits _ := rfl
  bits_ofBits _ := rfl
  bytes_eq x := IntegerLE.bytes_eq x.toUInt8

instance : IntegerLE UInt16 where
  bits := UInt16.toBitVec
  ofBits := UInt16.ofBitVec
  ofBits_bits _ := rfl
  bits_ofBits _ := rfl
  bytes_eq x := by
    change (Blob.uint16Bytes x).data.toList = KBytes.unpack 2 x.toNat
    simp [Blob.uint16Bytes, KBytes.unpack, ← UInt8.toNat_inj, Nat.shiftRight_eq_div_pow]

instance : IntegerLE Int16 where
  bits := Int16.toBitVec
  ofBits := Int16.ofBitVec
  ofBits_bits _ := rfl
  bits_ofBits _ := rfl
  bytes_eq x := IntegerLE.bytes_eq x.toUInt16

instance : IntegerLE UInt32 where
  bits := UInt32.toBitVec
  ofBits := UInt32.ofBitVec
  ofBits_bits _ := rfl
  bits_ofBits _ := rfl
  bytes_eq x := by
    change (Blob.uint32Bytes x).data.toList = KBytes.unpack 4 x.toNat
    simp [Blob.uint32Bytes, KBytes.unpack, ← UInt8.toNat_inj, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul]

instance : IntegerLE Int32 where
  bits := Int32.toBitVec
  ofBits := Int32.ofBitVec
  ofBits_bits _ := rfl
  bits_ofBits _ := rfl
  bytes_eq x := IntegerLE.bytes_eq x.toUInt32

instance : IntegerLE UInt64 where
  bits := UInt64.toBitVec
  ofBits := UInt64.ofBitVec
  ofBits_bits _ := rfl
  bits_ofBits _ := rfl
  bytes_eq x := by
    change (Blob.uint64Bytes x).data.toList = KBytes.unpack 8 x.toNat
    simp [Blob.uint64Bytes, KBytes.unpack, ← UInt8.toNat_inj, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul]

instance : IntegerLE Int64 where
  bits := Int64.toBitVec
  ofBits := Int64.ofBitVec
  ofBits_bits _ := rfl
  bits_ofBits _ := rfl
  bytes_eq x := IntegerLE.bytes_eq x.toUInt64

instance : IntegerLE UInt128 where
  bits := UInt128.toBitVec
  ofBits := UInt128.mk
  ofBits_bits _ := rfl
  bits_ofBits _ := rfl
  bytes_eq _ := rfl

instance : IntegerLE Int128 where
  bits := Int128.toBitVec
  ofBits := Int128.mk
  ofBits_bits _ := rfl
  bits_ofBits _ := rfl
  bytes_eq _ := rfl

end ByteStruct
end Silmaril
