module

import Silmaril.Prelude.ByteStruct.Codec.Thms
meta import Silmaril.Prelude.ByteStruct.Codec.Thms

/-! # Field geometry, exact-width integers and a raw byte payload -/

namespace Silmaril.ByteStruct.Examples

open ScalarABI (Target)

example : (field UInt128).toPair = (16, 16) := rfl
example : (field Int64).toPair = (8, 8) := rfl
example : (fieldAt Target.i386SysV Int64).toPair = (8, 4) := rfl
example : field Int32 = field UInt32 := rfl
example : (field (Blob.FixedBytes 0)).toPair = (0, 1) := rfl
example : Alignment.align (profile := Target.x86_64SysV) (α := ByteArray) = 1 := rfl

example (x : Int128) : Blob.toBlob x = Blob.ofBytes (Blob.bytes x) :=
  Blob.toBlob_eq_ofBytes x
example (x : UInt128) : decode? UInt128 (Blob.bytes x) = some x := decode_bytes x
example (b : ByteArray) : decode? Int16 b = none ↔ b.size ≠ 2 :=
  IntegerLE.decode_eq_none b
example (s : Span) (b : ByteArray) (x : Int32) (h : Blob.ReadBoth (Blob.segment s) b x) :
    project? Int32 s b = some x := project_of_readBoth h

-- The same two bytes have different signed and unsigned interpretations.
#guard decode? Int16 ⟨#[0xfe, 0xff]⟩ == some (-2)
#guard decode? UInt16 ⟨#[0xfe, 0xff]⟩ == some 65534
#guard (Blob.bytes (0x0123456789abcdef : UInt64)).data == #[0xef, 0xcd, 0xab, 0x89, 0x67, 0x45, 0x23, 1]

-- Check both halves of a wide literal and the minimum signed bit pattern.
private meta def wide : UInt128 := 0x0f0e0d0c0b0a09080706050403020100
#guard (Blob.bytes wide).data == #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
#guard decode? UInt128 (Blob.bytes wide) == some wide
#guard (decode? Int128 (Blob.bytes (UInt128.ofNat (2^127)))).map Int128.toInt == some (-(2^127))
#guard (Blob.bytes (-1 : Int128)).data == Array.replicate 16 0xff
#guard decode? Int32 ⟨#[0, 0, 0]⟩ == none
#guard decode? UInt8 ⟨#[0, 1]⟩ == none

-- Packed layouts may place an integer at an unaligned offset.
#guard project? UInt32 ⟨1, 4⟩ ⟨#[0xff, 0x78, 0x56, 0x34, 0x12, 0xff]⟩ == some 0x12345678

-- Read from a caller-supplied span. The byte field has no length prefix.
private meta def packet : ByteArray := ⟨#[0xab, 0, 0xfe, 0xff, 7, 0, 9]⟩
#guard project? Int16 ⟨2, 2⟩ packet == some (-2)
#guard (project? ByteArray ⟨4, 3⟩ packet).map ByteArray.data == some #[7, 0, 9]
#guard (project? ByteArray ⟨7, 0⟩ packet).map ByteArray.size == some 0
#guard (project? ByteArray ⟨8, 0⟩ packet).isNone
#guard (project? UInt32 ⟨4, 4⟩ packet).isNone
#guard (project? (Blob.FixedBytes 3) ⟨4, 3⟩ packet).isSome
#guard (project? (Blob.FixedBytes 2) ⟨4, 3⟩ packet).isNone

end Silmaril.ByteStruct.Examples
