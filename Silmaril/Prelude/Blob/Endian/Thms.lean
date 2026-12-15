module

public import Silmaril.Prelude.Blob.Endian.Defs
public import Silmaril.Prelude.Blob.Order.Thms
import Silmaril.Proofs.Prelude.Blob.Endian.Words

/-! # Unsigned words in both byte orders -/

@[expose] public section
namespace Silmaril.Blob

instance : UnsignedLE UInt8 where
  toNat := UInt8.toNat
  decode _ := rfl
  lt_iff _ _ := UInt8.lt_iff_toNat_lt

instance : UnsignedLE UInt16 where
  toNat := UInt16.toNat
  decode x := by exact Proofs.Blob.Endian.decode16 x
  lt_iff _ _ := UInt16.lt_iff_toNat_lt

instance : UnsignedLE UInt32 where
  toNat := UInt32.toNat
  decode x := by exact Proofs.Blob.Endian.decode32 x
  lt_iff _ _ := UInt32.lt_iff_toNat_lt

instance : UnsignedLE UInt64 where
  toNat := UInt64.toNat
  decode x := by exact Proofs.Blob.Endian.decode64 x
  lt_iff _ _ := UInt64.lt_iff_toNat_lt

variable {W : Type} [Image W] [Bytes W] [Sized W] [LT W] [UnsignedLE W]

theorem bytes_be (x : W) : (bytes (be x)).data.toList = (bytes x).data.toList.reverse :=
  Array.toList_reverse

theorem decode_be (x : W) : KBytes.leVal (bytes (be x)).data.toList.reverse = UnsignedLE.toNat x := by
  rw [bytes_be, List.reverse_reverse, UnsignedLE.decode]

theorem bytes_be_lt (x y : W) : bytes (be x) < bytes (be y) ↔ x < y :=
  Proofs.Blob.Endian.order x y

theorem coe_be_lt (x y : W) : (be x : Blob) < (be y : Blob) ↔ x < y :=
  (ofBytes_lt _ _).trans (bytes_be_lt x y)

end Silmaril.Blob
