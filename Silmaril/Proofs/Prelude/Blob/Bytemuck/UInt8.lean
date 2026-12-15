module

public import Silmaril.Prelude.Blob.Bytemuck.Defs

public section
namespace Silmaril.Proofs.Blob.Bytemuck

theorem uint8Pattern (b : Blob) (h : Blob.SizeSupport UInt8 (Blob.length b)) :
    ∃ x : UInt8, Blob.IsImage x b := by
  have he : b.out.data.size = 1 := ((Blob.fixed_support _).mp h).2.symm
  obtain ⟨x, hx⟩ := Array.size_eq_one_iff.mp he
  refine ⟨x, ?_⟩
  exact (Blob.ofBytes_out b).symm.trans (congrArg Blob.ofBytes (ByteArray.ext hx))

theorem uint8Range (n : Int) :
    (∃ x : UInt8, (x.toNat : Int) = n) ↔ 0 ≤ n ∧ n ≤ 255 := by
  constructor
  · rintro ⟨x, rfl⟩
    have := x.toNat_lt
    omega
  · intro h
    refine ⟨UInt8.ofNat n.toNat, ?_⟩
    change ((n.toNat % 256 : Nat) : Int) = n
    omega

end Silmaril.Proofs.Blob.Bytemuck
