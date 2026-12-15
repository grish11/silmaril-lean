module

import Silmaril.Prelude.Blob.Bytemuck.Thms
import Silmaril.Prelude.Blob.Facts.Thms

namespace Silmaril.Blob

example : (bytes (0x1234 : UInt16)).data = #[0x34, 0x12] := by decide
example : (bytes (0x12345678 : UInt32)).data = #[0x78, 0x56, 0x34, 0x12] := by decide
example : (bytes (0x0123456789abcdef : UInt64)).data =
    #[0xef, 0xcd, 0xab, 0x89, 0x67, 0x45, 0x23, 0x01] := by decide
example : width (UInt8 × Vector UInt32 3) = 13 := rfl
example : byteLength ([1, 2, 3] : List UInt16) = 6 := rfl
example : byteLength ([#v[]] : List (Vector UInt8 0)) = 0 := rfl
example : Pod UInt8 := inferInstance
example : Pod (UInt16 × UInt32 × UInt64) := inferInstance
example : Zeroable UInt8 := inferInstance
example : NoUninit UInt64 := inferInstance
example : Contiguous UInt8 UInt8 (fun x => x.toNat) := inferInstance

example : ConstantPadding UInt64 := inferInstance
example : ConstantPadding (Padding 3) := inferInstance
example (xs : List UInt32) : Catenates xs xs := (catenates_iff_bytes xs xs).2 rfl
example (xs : Vector UInt16 3) : Catenates xs.toList xs :=
  (catenates_iff_bytes xs.toList xs).2 rfl

example : width (UInt16 × Padding 3) = 5 := rfl
example : byteLength ([default] : List (Padding 3)) = 3 := rfl
example : Pod (FixedBytes 0) := inferInstance
example : Zeroable (Padding 7) := inferInstance

example (n : Nat) : Pod (Vector UInt8 n) := inferInstance
example : Pod (UInt8 × Vector UInt8 0) := inferInstance
example : AnyBitPattern (UInt8 × Padding 2) := inferInstance

example : bytes ([] : List (Vector UInt8 0)) = bytes ([#v[]] : List (Vector UInt8 0)) := rfl

example : True := by
  fail_if_success have _ : Image (List ByteArray) := inferInstance
  trivial

example : NoUninit (Padding 0) := inferInstance
example : ConstantPadding (UInt16 × Padding 1) := inferInstance
example (n : Nat) : ConstantPadding (Vector (Padding 2 × UInt8) n) := inferInstance
example : Zeroable (UInt16 × Padding 1) := inferInstance

universe u v
variable {S : Type u} {T : Type v} [Image S] [Image T] [Sized S] [Sized T]

example [NoUninit S] [NoUninit T] : NoUninit (S × T) := inferInstance
example [NoUninit S] {n : Nat} : NoUninit (Vector S n) := inferInstance
example [Zeroable S] [Zeroable T] : Zeroable (S × T) := inferInstance
example [Zeroable S] {n : Nat} : Zeroable (Vector S n) := inferInstance
example [ConstantPadding S] [ConstantPadding T] : ConstantPadding (S × T) := inferInstance
example [ConstantPadding S] {n : Nat} : ConstantPadding (Vector S n) := inferInstance

end Silmaril.Blob
