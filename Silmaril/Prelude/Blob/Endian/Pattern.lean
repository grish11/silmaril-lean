module

public import Silmaril.Prelude.Blob.Endian.Thms
public import Silmaril.Prelude.Blob.Bytemuck.Thms

/-! Reversing a fixed-width word preserves coverage of its byte patterns. -/

public section
namespace Silmaril.Blob

variable {W : Type} [Image W] [Bytes W] [Sized W] [LT W] [UnsignedLE W] [Pod W] [Nonempty W]

theorem BE.surjective (b : ByteArray) (h : b.size = width W) : ∃ x : BE W, bytes x = b := by
  obtain ⟨x, hx⟩ := Pod.surjective (S := W) ⟨b.data.reverse⟩ (Array.size_reverse.trans h)
  refine ⟨be x, ByteArray.ext (Array.ext' ?_)⟩
  rw [bytes_be, hx, Array.toList_reverse, List.reverse_reverse]

instance : AnyBitPattern (BE W) where
  covers b h := by
    obtain ⟨x, hx⟩ := BE.surjective (W := W) b.out ((fixed_support _).mp h).2.symm
    rw [← ofBytes_out b, ← hx]
    exact ⟨x, (Bytes.spec x).mem⟩

instance : Pod (BE W) := Pod.ofPattern

end Silmaril.Blob
