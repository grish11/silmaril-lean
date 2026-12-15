module

import Silmaril.Machine.VirtualAddress.Pointer.Representation
meta import Silmaril.Machine.VirtualAddress.Pointer.Representation
import Silmaril.Prelude.Unicode.Thms
meta import Silmaril.Prelude.Unicode.Thms

/-! Regression cases for scalar slots, numeric endpoints and canonical pointer halves. -/

namespace Silmaril.Machine.VirtualAddress

open ByteStruct (decode?)
open Blob (bytes)
open ScalarABI (Target)

example (abi : Target) :
    LayoutRep.Excluded (layoutRepIn abi Char) (HasNiche.sentinel (T := Char)) :=
  (ScalarChar.excluded abi _).2 HasNiche.excluded

example (abi : Target) :
    LayoutRep.Excluded (layoutRepIn abi VPtr57?) (HasNiche.sentinel (T := VPtr57?)) :=
  (Restricted.integer_excluded abi _).2 HasNiche.excluded

example : HasNiche (NonZero Int128) := inferInstance
example : HasNiche (Interior UInt128) := inferInstance
example : HasNiche (NonNull VPtr64?) := inferInstance
example : LayoutIso (NonNull VPtr48?) VPtr48 := inferInstance
example : LayoutRep.Selector (layoutRep (PlatformLayout Target.i386SysV (NonNull HPtr57?))) :=
  inferInstance
example : LayoutRep.Selector (layoutRep (Packed (Interior Int128))) := inferInstance
example : IsPacked Char := inferInstance
example : IsPacked (NonNull VPtr48?) := inferInstance
example : (layoutOf VPtr48).toPair = (8, 8) := rfl
example : (layoutIn Target.i386SysV VPtr48).toPair = (8, 4) := rfl
example : (layoutOf Char).toPair = (4, 4) := rfl
example : (ABI.field Target.x86_64SysV ScalarABI.CScalar.char).toPair = (1, 1) := rfl

example : ¬Nonempty (HasNiche VPtr64?) := by
  fail_if_success have : HasNiche VPtr64? := inferInstance
  exact fun ⟨n⟩ => Ptr.full64_no_niche n.sentinel n.excluded

example (x : HPtr57Interior) : Ptr.ofNonNull (Ptr.toNonNull x) = x := rfl
example (x : VPtr48) (b : ByteArray) :
    (layoutRep (NonNull VPtr48?)).valid (Ptr.toNonNull x) b ↔ (layoutRep VPtr48).valid x b :=
  Iff.rfl

-- One four-byte little-endian scalar versus its four-byte UTF-8 encoding.
#guard bytes '😀' == [0, 0xf6, 1, 0].toByteArray
#guard bytes (Blob.UTF8.mk '😀') == [0xf0, 0x9f, 0x98, 0x80].toByteArray
#guard bytes ['A'] != bytes "A"
#guard (decode? Char [0, 0, 0].toByteArray).isNone
#guard (decode? Char [0, 0, 0, 0, 0].toByteArray).isNone
#guard ([0, 0xd7ff, 0xe000, 0xfeff, 0xffff, 0x10000, 0x10ffff] : List UInt32).all fun u =>
  (decode? Char (bytes u)).map Char.val == some u
#guard ([0xd800, 0xdfff, 0x110000, 0xffffffff] : List UInt32).all fun u =>
  (decode? Char (bytes u)).isNone

#guard (decode? (NonZero Int64) (bytes (0 : Int64))).isNone
#guard (decode? (NonZero Int64) (bytes (-1 : Int64))).isSome
#guard (decode? (Interior Int8) (bytes (0 : Int8))).isSome
#guard (decode? (Interior Int8) (bytes Int8.minValue)).isNone
#guard (decode? (Interior Int8) (bytes Int8.maxValue)).isNone
#guard (decode? (Interior UInt64) (bytes (-1 : UInt64))).isNone

#guard (decode? VPtr48? (bytes (0 : UInt64))).isSome
#guard (decode? (NonNull VPtr48?) (bytes (0 : UInt64))).isNone
#guard (decode? VPtr48 (bytes (0 : UInt64))).isNone
#guard (decode? HPtr57Interior? (bytes (0 : UInt64))).isSome
#guard (decode? HPtr57Interior? (bytes (-1 : UInt64))).isNone
#guard (decode? VPtr48 (bytes (0x00007fffffffffff : UInt64))).isSome
#guard (decode? VPtr48? (bytes (0x0000800000000000 : UInt64))).isNone
#guard (decode? VPtr48 (bytes (0xffff800000000000 : UInt64))).isSome
#guard (decode? LPtr48 (bytes (0xffff800000000000 : UInt64))).isNone
#guard (decode? VPtr57? (bytes (0x0100000000000000 : UInt64))).isNone
#guard (decode? HPtr57 (bytes (0xff00000000000000 : UInt64))).isSome
#guard (decode? LPtr64? (bytes (0x8000000000000000 : UInt64))).isNone
#guard (decode? VPtr64? (bytes (0x8000000000000000 : UInt64))).isSome
#guard (decode? VPtr64 (bytes (-1 : UInt64))).isSome
#guard (decode? VPtr64Interior? (bytes (-1 : UInt64))).isNone

end Silmaril.Machine.VirtualAddress
