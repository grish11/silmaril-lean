module

public import Silmaril.Prelude.Blob.Packed.Defs
public import Silmaril.Prelude.Blob.Bytemuck.Thms
import Silmaril.Proofs.Prelude.Blob.Packed.Pattern

public section
namespace Silmaril

variable {n : Nat}

theorem ByteVec.slice?_blob (x : ByteVec n) (s : Span) :
    (ByteVec.slice? x s).map Blob.bytes = Blob.segment? s (Blob.bytes x) := by
  change _ = Blob.segment? s (Blob.buffer x.toListLE)
  rw [Blob.segment?_buffer, ByteVec.toListLE_length, ByteVec.slice?]
  split <;> first | rfl | exact congrArg (some ∘ Blob.buffer) (ByteVec.slice_toListLE x s ‹_›)

instance : Blob.AnyBitPattern (ByteVec n) where
  covers b h := by
    have len : b.out.size = n := ((Blob.fixed_support _).mp h).2.symm
    refine ⟨ByteVec.ofByteArray n b.out len, ?_⟩
    exact Blob.out_inj ((ByteVec.ofByteArray_toByteArray b.out len).symm.trans (Blob.out_ofBytes _).symm)

instance : Blob.Pod (ByteVec n) := Blob.Pod.ofPattern

instance {bits : Nat} [Blob.ByteWidth bits n] : Blob.AnyBitPattern (PackedNat bits) :=
  Proofs.Blob.Packed.pattern

instance {bits : Nat} [Blob.ByteWidth bits n] : Blob.Pod (PackedNat bits) := Blob.Pod.ofPattern

end Silmaril
