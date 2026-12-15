module

public import Silmaril.Prelude.Blob.Endian.Defs
public import Init.Data.ByteArray.Lex
import Silmaril.Prelude.Sector.Thms

public section
namespace Silmaril.Proofs.Blob.Endian

open Silmaril.Blob

theorem decode16 (x : UInt16) : KBytes.leVal (uint16Bytes x).data.toList = x.toNat := by
  have h := x.toNat_lt
  simp [uint16Bytes, KBytes.leVal, UInt16.toNat_toUInt8, UInt16.toNat_shiftRight,
    Nat.shiftRight_eq_div_pow] at * <;> omega

theorem decode32 (x : UInt32) : KBytes.leVal (uint32Bytes x).data.toList = x.toNat := by
  have h := x.toNat_lt
  simp [uint32Bytes, KBytes.leVal, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight,
    Nat.shiftRight_eq_div_pow] at * <;> omega

theorem decode64 (x : UInt64) : KBytes.leVal (uint64Bytes x).data.toList = x.toNat := by
  have h := x.toNat_lt
  simp [uint64Bytes, KBytes.leVal, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight,
    Nat.shiftRight_eq_div_pow] at * <;> omega

theorem order {W : Type} [Blob.Image W] [Bytes W] [Sized W] [LT W] [UnsignedLE W] (x y : W) :
    bytes (be x) < bytes (be y) ↔ x < y := by
  change (bytes x).data.reverse < (bytes y).data.reverse ↔ _
  rw [← Array.lt_toList, Array.toList_reverse, Array.toList_reverse,
    Base256.lt_iff_leVal_reverse_lt, List.reverse_reverse, List.reverse_reverse,
    UnsignedLE.decode, UnsignedLE.decode, ← UnsignedLE.lt_iff]
  simp only [List.length_reverse, Array.length_toList]
  exact (bytes_size x).trans (bytes_size y).symm

end Silmaril.Proofs.Blob.Endian
