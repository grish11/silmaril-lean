module

import Silmaril.Prelude.Blob.Length.Algebra
meta import Silmaril.Prelude.Blob.Length.Algebra

namespace Silmaril

open Blob

example : PreservesLength ByteArray.size := inferInstance
example : PreservesLength KnownBlob.size := inferInstance
example (s : ByteArray) : (s : KnownBlob).size = s.size := rfl
example (x : UInt16) : (x : FinBlob 2).blob = (x : Blob) := rfl
example (x : UInt64 × UInt32) : FinBlob 12 := x
example (xs : Vector UInt16 3) : FinBlob 6 := xs
example (xs : List UInt32) : (xs : KnownBlob).size = xs.length * 4 := rfl
example (x : FinBlob 5) : (x : KnownBlob).size = 5 := rfl
example (x : KnownBlob) : (x : Blob) = x.blob := rfl
example (x : FinBlob 5) : (x : Blob) = x.blob := rfl

example {S : Type 1} [Blob.Image S] [BlobLike S] [Sized S] {n : Nat} [HasWidth S n]
    (s : S) : ((s : FinBlob n) : Blob) = (s : Blob) := rfl

example {S : Type} [Blob.Image S] [BlobLike S] [DynSized S] [Bytes S] (s : S) :
    (s : KnownBlob).size = (bytes s).size :=
  PreservesLength.eq_bytes_size (f := byteLength) s

example (a b : KnownBlob) : byteLength (a * b) = byteLength a + byteLength b :=
  PreservesLength.map_mul a b

example (a b c : KnownBlob) : a * b * c = a * (b * c) := mul_assoc a b c
example (a : KnownBlob) : KnownBlob.sigmaEquiv.symm (KnownBlob.sigmaEquiv a) = a := rfl
example (x : FinBlob 3) (y : FinBlob 4) : FinBlob 7 := x ++ y
example : (0 : FinBlob 3).blob.out = ⟨#[0, 0, 0]⟩ := by
  rw [FinBlob.blob_zero, zero, out_ofBytes]; decide

-- Width mismatches and attempts to recover erased data cannot synthesize a provider.
example : True := by
  fail_if_success have : HasWidth UInt16 3 := inferInstance
  fail_if_success have : FinBlob 3 := (0 : UInt16)
  fail_if_success have : Bytes KnownBlob := inferInstance
  fail_if_success have : Bytes (FinBlob 4) := inferInstance
  fail_if_success have : DynSized Blob := inferInstance
  trivial

#guard ((0x1234 : UInt16) : KnownBlob).size == 2
#guard (toKnownBlob ([1, 2, 3] : List UInt32)).size == 12
#guard (KnownBlob.sigmaEquiv (toKnownBlob (0 : UInt32))).1 == 4
#guard (KnownBlob.ofSigma ⟨7, FinBlob.zero 7⟩).size == 7
#guard ((toKnownBlob (42 : UInt8)).fixed? 1).isSome
#guard ((toKnownBlob (42 : UInt8)).fixed? 2).isNone
#guard (toKnownBlob (1 : UInt8) * toKnownBlob (1 : UInt64)).size == 9

end Silmaril
