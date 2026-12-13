module

import Silmaril.Prelude.Blob.Facts.Thms
meta import Silmaril.Prelude.Blob.Facts.Defs

namespace Silmaril.Blob

private def a : ByteArray := ⟨#[2, 7, 2]⟩
private def b : ByteArray := ⟨#[7, 2]⟩

example : BlobLike? ByteArray := inferInstance
example : IsEmpty ByteArray.empty := Bytes.spec _
example : HasLen (zero 37) 37 := hasLen_iff_length.2 (length_zero _)
example (xs : List ByteArray) (b : ByteArray) [Catenates xs b] :
    bytes b = concatBytes (xs.map bytes) := (catenates_iff_bytes _ _).1 inferInstance
example : Catenates [a, b] (a ++ b) := (catenates_iff_bytes _ _).2 (by decide)
example : Catenates ([] : List ByteArray) ByteArray.empty := (catenates_iff_bytes _ _).2 rfl

private theorem joined : Appends a b (a ++ b) :=
  (appends_iff _ _ _).2 (append_ofBytes _ _).symm

example : IsPrefix a (a ++ b) := Appends.isPrefix joined
example : IsSuffix b (a ++ b) := Appends.isSuffix joined
example : Reads (segment ⟨1, 2⟩) a b := ⟨(readBoth_segment_iff _ _ _).2 (by decide)⟩

example : Memchr a 2 (some 0) := (memchr_iff _ _ _).2 (by decide +kernel)
example : Memchr a 3 none := (memchr_iff _ _ _).2 (by decide +kernel)
example : Memcmp a b .lt := (memcmp_iff _ _ _).2 (by decide)
example : MemcmpAt a 1 b 0 2 .eq := (memcmpAt_iff _ _ _ _ _ _).2 (by decide)
example : memcmpAt? a 3 b 2 0 = some .eq := by decide
example : memcmpAt? a 1 b 1 2 = none := by decide
example : Memcpy a ⟨0, 2⟩ a 1 (⟨#[2, 2, 7]⟩ : ByteArray) :=
  (memcpy_iff _ _ _ _ _).2 (by decide)
example : memcpy? a ⟨3, 1⟩ b 0 = none := by decide
example : memcpy? a ⟨0, 1⟩ b 2 = none := by decide

-- Compiled snapshot copy, including aliasing and the empty boundary.
#guard memcpy? a ⟨0, 2⟩ a 1 == some ⟨#[2, 2, 7]⟩
#guard memcpy? a ⟨3, 0⟩ b 2 == some b
#guard memcmp (⟨#[0xff]⟩ : ByteArray) (⟨#[0x01]⟩ : ByteArray) == .gt

end Silmaril.Blob
