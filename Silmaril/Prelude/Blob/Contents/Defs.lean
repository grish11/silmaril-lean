module

public import Silmaril.Prelude.Blob.Sized.Thms
public import Silmaril.Prelude.Span.KBytes.Thms
public import Silmaril.Prelude.Bytes.Thms

/-! # Finite byte contents and kernel ropes -/

@[expose] public section
namespace Silmaril

namespace Blob
universe u

/-- Preserve the order and every trailing byte. -/
abbrev buffer (xs : List UInt8) : ByteArray := ⟨⟨xs⟩⟩

/-- Use an independent length computation. The byte provider occurs only in the proof. -/
@[instance_reducible] def DynSized.withLength {S : Type u} [Image S] [Bytes S]
    (len : S → Nat) (h : ∀ s, (bytes s).size = len s) : DynSized S :=
  ⟨len, DynSized.ofBytes.inhabitedImage, fun hs => (DynSized.ofBytes.size_eq hs).trans (h _)⟩

instance : Image (Array UInt8) := imageOfBytes ByteArray.mk
instance : Bytes (Array UInt8) := Bytes.ofFn ByteArray.mk
instance : DynSized (Array UInt8) := DynSized.withLength Array.size (fun _ => rfl)

instance : Image KBytes := imageOfBytes KBytes.toByteArray
instance : Bytes KBytes := Bytes.ofFn KBytes.toByteArray

end Blob

/-- Count leaf widths without unpacking bytes or trusting internal caches. -/
def KBytes.contentsLength : KBytes → Nat
  | .leaf n _ => n
  | .node _ l r => l.contentsLength + r.contentsLength

end Silmaril
