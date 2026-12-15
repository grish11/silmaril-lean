module

public import Silmaril.Prelude.ByteStruct.Codec.Defs

/-! # Inverting the low base-256 digits at an exact bit width -/

public section

namespace Silmaril.Proofs.Prelude.ByteStruct.Codec

open Silmaril.ByteStruct

universe u
variable {α : Type u} [Blob.Image α] [Blob.Bytes α] [Blob.Sized α] [IntegerLE α]

private theorem modulus (n : Nat) : 2 ^ (8 * n) = 256 ^ n :=
  Nat.pow_mul 2 8 n

theorem read_bytes (x : α) : IntegerLE.read? α (Blob.bytes x) = some x := by
  have h : (Blob.bytes x).size = Blob.width α := Blob.bytes_size x
  rw [IntegerLE.read?, ite_eq_left h, IntegerLE.bytes_eq, KBytes.leVal_unpack, ← modulus,
    Nat.mod_eq_of_lt (IntegerLE.bits x).isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    IntegerLE.ofBits_bits]

theorem bytes_of_read {b : ByteArray} {x : α} (h : IntegerLE.read? α b = some x) :
    Blob.bytes x = b := by
  unfold IntegerLE.read? at h
  split at h
  · rename_i hw
    have hl : b.data.toList.length = Blob.width α := hw
    have hv := KBytes.leVal_unpack b.data.toList.length (KBytes.leVal b.data.toList)
    rw [KBytes.unpack_leVal] at hv
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [← Option.some.inj h, IntegerLE.bytes_eq, IntegerLE.bits_ofBits, BitVec.toNat_ofNat,
      modulus, ← hl, ← hv, KBytes.unpack_leVal]
  · cases h

end Silmaril.Proofs.Prelude.ByteStruct.Codec
