module

public import Silmaril.Process.Memory.RegionExtension
public import Silmaril.Prelude.Blob.Window.Thms

/-! # Process bytes visible to a particular access -/

@[expose] public section
namespace Silmaril.Process.Memory

/-- Preserve the process address bound, including its rule for empty requests.
Unpermitted bytes and missing backing impose no constraints on completions. -/
def blobWindow (m : Memory) (access : Access) (s : Span)
    (_bound : s.start < addressLimit ∧ s.Fits addressLimit) : Blob.Window :=
  ⟨s, fun a => if m.permits access a then (m.bytes.get? a).map UInt8.ofBitVec else none⟩

end Silmaril.Process.Memory
