module

public import Silmaril.Process.Memory.Blob.Defs
import Silmaril.Proofs.Process.Memory.Blob.Basic

public section
namespace Silmaril.Process.Memory

variable {m : Memory} {s : Span} {access : Access}
  {bound : s.start < addressLimit ∧ s.Fits addressLimit}

theorem canonImage_of_readWith {xs : List Byte} (h : m.readWith access s.start s.length = some xs) :
    Blob.CanonImage (m.blobWindow access s bound) (Blob.ofBytes (Blob.buffer (xs.map UInt8.ofBitVec))) :=
  Proofs.Process.Memory.Blob.read h

theorem RegionExtension.blobWindow_refine {after : Memory} (e : RegionExtension m after) {b : Blob}
    (h : Blob.IsImage (after.blobWindow access s bound) b) :
    Blob.IsImage (m.blobWindow access s bound) b :=
  Proofs.Process.Memory.Blob.refine e h

end Silmaril.Process.Memory
