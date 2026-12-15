module

public import Silmaril.Prelude.Blob.Packed.Defs
public import Silmaril.Prelude.Blob.Bytemuck.Thms

public section
namespace Silmaril.Proofs.Blob.Packed

theorem pattern {bits n : Nat} [Blob.ByteWidth bits n] :
    Blob.AnyBitPattern (PackedNat bits) := by
  constructor
  intro b h
  let xs := b.out.data.toList
  have len : xs.length = n := ((Blob.fixed_support _).mp h).2.symm
  have exactLen : xs.length = bits / 8 := by rw [Blob.ByteWidth.eq (bits := bits)]; omega
  let v : PackedNat bits := PackedNat.ofListLEWrap xs
  have spelling : v.toListLE = xs := PackedNat.toListLE_of_ofListLE?_of_length
    (PackedNat.ofListLE?_eq_some_ofListLEWrap (Nat.le_of_eq exactLen)) exactLen
  exact ⟨v, (Blob.ofBytes_out b).symm.trans (congrArg (Blob.ofBytes ∘ Blob.buffer) spelling.symm)⟩

end Silmaril.Proofs.Blob.Packed
