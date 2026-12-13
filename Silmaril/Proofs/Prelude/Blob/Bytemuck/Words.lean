module

public import Silmaril.Prelude.Blob.Bytemuck.Defs

public section
namespace Silmaril.Proofs.Blob.Bytemuck
open Silmaril.Blob

/-- Build a word from two half-width patterns, low half first. -/
private theorem double {S T : Type}
    [Blob.Image S] [Sized S] [Bytes S] [Nonempty S] [AnyBitPattern (S × S)]
    [Blob.Image T] [Sized T] [Bytes T] (f : S → S → T)
    (hw : width T = width (S × S))
    (hf : ∀ x y, bytes (f x y) = bytes x ++ bytes y) : AnyBitPattern T := by
  constructor
  intro b h
  have he := hw.symm.trans ((fixed_support _).mp h).2
  obtain ⟨⟨x, y⟩, hp⟩ := AnyBitPattern.covers (S := S × S) b
    ((fixed_support _).mpr ⟨inferInstance, he⟩)
  refine ⟨f x y, ((Bytes.spec _).iff_eq _).mpr ?_⟩
  rw [hf]
  exact (pairSpec (x, y)).only hp

private theorem pack16 (x y : UInt8) :
    uint16Bytes (UInt16.ofNat (x.toNat + 2 ^ 8 * y.toNat)) =
      uint8Bytes x ++ uint8Bytes y := by
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  apply ByteArray.ext
  simp only [uint16Bytes, uint8Bytes, ByteArray.data_append]
  congr 12
  all_goals
    apply UInt8.toNat_inj.mp
    simp only [UInt16.toNat_toUInt8, UInt16.toNat_shiftRight, UInt16.toNat_ofNat',
      Nat.shiftRight_eq_div_pow]
    simp at * <;> omega

private theorem pack32 (x y : UInt16) :
    uint32Bytes (UInt32.ofNat (x.toNat + 2 ^ 16 * y.toNat)) =
      uint16Bytes x ++ uint16Bytes y := by
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  apply ByteArray.ext
  simp only [uint32Bytes, uint16Bytes, ByteArray.data_append]
  congr 12
  all_goals
    apply UInt8.toNat_inj.mp
    simp only [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, UInt32.toNat_ofNat',
      UInt16.toNat_toUInt8, UInt16.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    simp at * <;> omega

private theorem pack64 (x y : UInt32) :
    uint64Bytes (UInt64.ofNat (x.toNat + 2 ^ 32 * y.toNat)) =
      uint32Bytes x ++ uint32Bytes y := by
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  apply ByteArray.ext
  simp only [uint64Bytes, uint32Bytes, ByteArray.data_append]
  congr 12
  all_goals
    apply UInt8.toNat_inj.mp
    simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_ofNat',
      UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    simp at * <;> omega

theorem uint16 [AnyBitPattern (UInt8 × UInt8)] : AnyBitPattern UInt16 :=
  double (fun x y : UInt8 => UInt16.ofNat (x.toNat + 2 ^ 8 * y.toNat)) rfl pack16

theorem uint32 [AnyBitPattern (UInt16 × UInt16)] : AnyBitPattern UInt32 :=
  double (fun x y : UInt16 => UInt32.ofNat (x.toNat + 2 ^ 16 * y.toNat)) rfl pack32

theorem uint64 [AnyBitPattern (UInt32 × UInt32)] : AnyBitPattern UInt64 :=
  double (fun x y : UInt32 => UInt64.ofNat (x.toNat + 2 ^ 32 * y.toNat)) rfl pack64

end Silmaril.Proofs.Blob.Bytemuck
