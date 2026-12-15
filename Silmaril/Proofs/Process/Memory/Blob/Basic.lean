module

public import Silmaril.Process.Memory.Blob.Defs

public section
namespace Silmaril.Proofs.Process.Memory.Blob

open Silmaril.Process
variable {m : Memory} {s : Span} {access : Access}
  {bound : s.start < addressLimit ∧ s.Fits addressLimit}

theorem read {xs : List Byte} (h : m.readWith access s.start s.length = some xs) :
    Blob.CanonImage (m.blobWindow access s bound) (Blob.ofBytes (Blob.buffer (xs.map UInt8.ofBitVec))) := by
  have len := Memory.readWith_length h
  apply Blob.Window.canonImage_of_exact
  · simp [len, Memory.blobWindow]
  · intro i hi
    change i < s.length at hi
    have ok := ((Memory.checkSpan_iff _ _ _ _).mp (Memory.readWith_permitted h)).2.2 i hi
    have get := Memory.readWith_get h i (len ▸ hi)
    simp [Memory.blobWindow, ok, len, hi]
    exact get

theorem refine {after : Memory} (e : Memory.RegionExtension m after) {b : Blob}
    (h : Blob.IsImage (after.blobWindow access s bound) b) :
    Blob.IsImage (m.blobWindow access s bound) b := by
  apply Blob.Window.refine (h := h)
  intro i _ v hv
  by_cases ok : m.permits access (s.start + i) = true
  · simpa [ok, e.permits ok, e.bytes] using hv
  · simp [ok] at hv

end Silmaril.Proofs.Process.Memory.Blob
