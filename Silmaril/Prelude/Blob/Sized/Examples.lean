module

import Silmaril.Prelude.Blob.Sized.Thms
import Silmaril.Prelude.Blob.Facts.Thms
meta import Silmaril.Prelude.Blob.Sized.Defs

namespace Silmaril.Blob

universe u
variable {S : Type u} [Image S] [Sized S]

example (s : S) : HasLen s (width S) := inferInstance
example (s : UInt16) : HasLen s 2 := inferInstance
example : True := by
  fail_if_success have : HasLen (0 : UInt16) 3 := inferInstance
  trivial

-- Abstract providers need neither executable bytes nor a competing global instance.
example [BlobLike S] (s : S) (b : UInt8) : IsCanon (s, b) := by
  letI : BlobLike (S × UInt8) := pairCanon
  infer_instance

example [BlobLike S] (xs : List S) : IsCanon xs := by
  letI : BlobLike (List S) := listCanon
  infer_instance

example [BlobLike S] {n : Nat} (xs : Vector S n) : IsCanon xs := by
  letI : BlobLike (Vector S n) := vectorCanon n
  infer_instance

example [BlobLike S] (xs : List S) : Catenates xs xs := listCanonImage xs
example [BlobLike S] {n : Nat} (xs : Vector S n) : Catenates xs.toList xs := vectorCanonImage xs

-- The caller may already have selected an independent canonical evaluator.
example [BlobLike S] [Bytes S] (xs : List S) : Catenates xs xs :=
  (catenates_iff_bytes xs xs).2 rfl

example [Bytes S] [BlobLike S] {n : Nat} (xs : Vector S n) : Catenates xs.toList xs :=
  (catenates_iff_bytes xs.toList xs).2 rfl

example [Bytes S] [BlobLike S] (xs : List S) :
    listCanon.value xs = ofBytes (bytes xs) :=
  Silmaril.Canon.value_unique listCanon.toCanon Bytes.toCanon xs

-- The compiler rewrite preserves the logical cons equation and byte order.
example (b : ByteArray) (bs : List ByteArray) :
    concatBytes (b :: bs) = b ++ concatBytes bs := rfl

#guard concatBytes [] == ByteArray.empty
#guard concatBytes [⟨#[3, 2]⟩, ByteArray.empty, ⟨#[1]⟩] == ⟨#[3, 2, 1]⟩
#guard sequenceBytes ([0x1234, 0x5678] : List UInt16) == ⟨#[0x34, 0x12, 0x78, 0x56]⟩

end Silmaril.Blob
