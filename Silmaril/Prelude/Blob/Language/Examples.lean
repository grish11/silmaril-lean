module

import Silmaril.Prelude.Blob.Language.Thms

namespace Silmaril

example (b : Blob) : Blob.CanonImage (b : BlobSet) b := Blob.canonImage_toBlobSet b
example (s : Blobs) : Blob.HasImage s := inferInstance
example (s : Blob?) : Blob.IsAtom s := inferInstance
example : Blob.NoImage Blob?.empty := inferInstance
noncomputable example : BlobLike? Blob? := inferInstance

example (b : Blob) : (Blob?.ofOption (some b)).toOption = some b := by simp
example (s : Blob?) (h : Blob.HasImage s) : (s.toBlob h).toBlobSet = s.toBlobSet := rfl
example (s : Blobs) (h : Blob.IsAtom s) : (s.toBlob h).toBlobSet = s.toBlobSet := rfl

example : (1 : BlobSet) ≠ ∅ := fun h =>
  (BlobSet.mem_empty _).mp (h ▸ (BlobSet.mem_one ByteArray.empty).mpr rfl)

example (a b : ByteArray) (h : a ≠ b) : ¬ Blob.IsAtom (BlobSet.singleton a ∪ BlobSet.singleton b) :=
  fun k => h ((BlobSet.isAtom_iff _).mp k (Or.inl rfl) (Or.inr rfl))

example (s : BlobSet) : ByteArray.empty ∈ s.star := BlobSet.Repeats.nil
example : BlobSet.star ∅ = 1 := BlobSet.star_empty

example (s : BlobSet) (a b : ByteArray) (ha : a ∈ s) (hb : b ∈ s) : a ++ b ∈ s.star := by
  have h := BlobSet.Repeats.cons ha (BlobSet.Repeats.cons hb .nil)
  change BlobSet.Repeats s _
  simpa using h

end Silmaril
