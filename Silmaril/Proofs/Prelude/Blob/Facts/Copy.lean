module

public import Silmaril.Prelude.Blob.Facts.Defs

public section

namespace Silmaril.Proofs.Blob

theorem memcpy?_size {a b c : ByteArray} {span : Span} {i : Nat}
    (h : Silmaril.Blob.memcpy? a span b i = some c) : c.size = b.size := by
  unfold Silmaril.Blob.memcpy? at h
  split at h <;> cases h
  rename_i bounds
  simp only [Span.Fits, Span.stop] at bounds
  rw [ByteArray.copySlice_eq_append]
  simp only [ByteArray.size_append, ByteArray.size_extract]
  simp only [ByteArray.size] at *
  omega

end Silmaril.Proofs.Blob
