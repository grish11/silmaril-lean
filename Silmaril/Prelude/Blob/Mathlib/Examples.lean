module

import Silmaril.Prelude.Blob.Mathlib.Thms
import Silmaril.Prelude.Blob.Facts.Thms

namespace Silmaril

noncomputable example : Monoid Blob := inferInstance
example : Monoid BlobSet := inferInstance
noncomputable example : LinearOrder Blob := inferInstance
example : PartialOrder BlobSet := inferInstance

example (a b : Blob) : Blob.singletonHom (a ++ b) = (a : BlobSet) * (b : BlobSet) :=
  Blob.singletonHom.map_mul a b

example (a : Blob) : Blob.toBlobHom Blob a = a := rfl
example (s t : BlobSet) : s ≤ t ↔ ∀ ⦃x⦄, x ∈ s → x ∈ t := Iff.rfl
example (a b : Blob) : compare a b = Blob.memcmp a.out b.out := rfl

-- A proper prefix sorts first. A larger unsigned byte beats a longer suffix.
example : Blob.ofBytes ([255] : List UInt8).toByteArray < Blob.ofBytes ([255, 0] : List UInt8).toByteArray := by
  rw [Blob.ofBytes_lt, List.toByteArray_lt_toByteArray]
  decide +kernel

example : Blob.ofBytes ([127, 255] : List UInt8).toByteArray < Blob.ofBytes ([128] : List UInt8).toByteArray := by
  rw [Blob.ofBytes_lt, List.toByteArray_lt_toByteArray]
  decide +kernel

end Silmaril
