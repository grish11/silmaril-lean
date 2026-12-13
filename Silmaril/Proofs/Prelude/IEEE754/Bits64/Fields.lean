module

public import Silmaril.Prelude.IEEE754.Bits64.Defs

/-! # Binary64 special-value tests through model unpacking and repacking -/

public section

namespace Silmaril.Proofs.Prelude.IEEE754.Bits64

open Float.Model Float.Model.UnpackedFloat
local notation "fmt" => Format.binary64

private theorem nan (b : BitVec Format.binary64.numBits) :
    (UnpackedFloat.unpack fmt b).isNaN =
    decide (unpackExponent b = -1#_ ∧ unpackMantissa b ≠ 0#_) := by
  simp only [UnpackedFloat.unpack]
  split <;> split <;> simp_all [UnpackedFloat.isNaN]
  by_cases hm : unpackMantissa b = 0#_ <;> simp [hm]

private theorem components (s : Sign) (e : BitVec 11) (m : BitVec 52) :
    (UnpackedFloat.unpack fmt (packComponents fmt s e m)).isNaN =
    decide (e = -1#11 ∧ m ≠ 0#52) := by
  rw [nan]
  change decide ((s.toBitVec ++ e ++ m).extractLsb' 52 11 = -1#11 ∧
    (s.toBitVec ++ e ++ m).extractLsb' 0 52 ≠ 0#52) = _
  rw [BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_of_le (by decide)]
  rw [Nat.sub_self, BitVec.extractLsb'_append_eq_right]

private theorem packed (x : UnpackedFloat) :
    (Float.Model.pack x).isNaN = x.isNaN := by
  change (UnpackedFloat.unpack fmt (UnpackedFloat.pack fmt x)).isNaN = _
  cases x with
  | notANumber => decide +kernel
  | infinity s => cases s <;> decide +kernel
  | zero s => cases s <;> decide +kernel
  | finite s m e h =>
    simp only [UnpackedFloat.pack, packedInfinity]
    split <;> (try split) <;> rw [components] <;> simp [UnpackedFloat.isNaN]
    intro he
    have hv := congrArg BitVec.toNat he
    simp at hv
    omega

theorem nanFields (u : UInt64) :
    (Float.Model.ofBits u).isNaN =
    decide (u.toBitVec.extractLsb' 52 11 = -1#11 ∧ u.toBitVec.extractLsb' 0 52 ≠ 0#52) :=
  (packed _).trans (nan _)

open Silmaril.IEEE754.Bits64

private theorem expBits (u : UInt64) :
    (exponent u).toBitVec = (u.toBitVec.extractLsb' 52 11).setWidth 64 := by
  change (u.toBitVec >>> 52) &&& 2047#64 = _
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [show 2047#64 = (BitVec.allOnes 11).setWidth 64 by decide]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  simp [hi, Bool.and_comm]

private theorem fracBits (u : UInt64) :
    (fraction u).toBitVec = (u.toBitVec.extractLsb' 0 52).setWidth 64 := by
  change u.toBitVec &&& 4503599627370495#64 = _
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [show 4503599627370495#64 = (BitVec.allOnes 52).setWidth 64 by decide]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  simp [hi, Bool.and_comm]

theorem fields (u : UInt64) : isNaN u = true ↔ exponent u = 2047 ∧ fraction u ≠ 0 := by
  change (Float.Model.ofBits u).isNaN = true ↔ _
  rw [nanFields]
  simp only [decide_eq_true_eq, ne_eq, ← UInt64.toBitVec_inj, expBits, fracBits]
  simp [← BitVec.toNat_inj]
  omega

private theorem inf (b : BitVec Format.binary64.numBits) :
    (UnpackedFloat.unpack fmt b).isInf =
    decide (unpackExponent b = -1#_ ∧ unpackMantissa b = 0#_) := by
  simp only [UnpackedFloat.unpack]
  split <;> split <;> simp_all [UnpackedFloat.isInf]
  by_cases hm : unpackMantissa b = 0#_ <;> simp [hm]

private theorem infComponents (s : Sign) (e : BitVec 11) (m : BitVec 52) :
    (UnpackedFloat.unpack fmt (packComponents fmt s e m)).isInf =
    decide (e = -1#11 ∧ m = 0#52) := by
  rw [inf]
  change decide ((s.toBitVec ++ e ++ m).extractLsb' 52 11 = -1#11 ∧
    (s.toBitVec ++ e ++ m).extractLsb' 0 52 = 0#52) = _
  rw [BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_of_le (by decide)]
  rw [Nat.sub_self, BitVec.extractLsb'_append_eq_right]

private theorem packedFinite (s : Sign) (m : Nat) (e : Int) (h : 0 < m)
    (he : (e + Format.binary64.exponentBias + 52).toNat < 2047) :
    (Float.Model.pack (.finite s m e h)).isInf = false := by
  change (UnpackedFloat.unpack fmt (UnpackedFloat.pack fmt (.finite s m e h))).isInf = false
  simp only [UnpackedFloat.pack]
  split
  · simp_all; omega
  · split <;> rw [infComponents] <;> simp
    intro eq
    have hv := congrArg BitVec.toNat eq
    simp at hv
    omega

private theorem packedInf (s : Sign) : (Float.Model.pack (.infinity s)).isInf = true := by
  cases s <;> decide +kernel

private theorem packedZeroInf (s : Sign) : (Float.Model.pack (.zero s)).isInf = false := by
  cases s <;> decide +kernel

private theorem infFields (b : BitVec Format.binary64.numBits) :
    (Float.Model.pack (UnpackedFloat.unpack fmt b)).isInf =
    decide (unpackExponent b = -1#_ ∧ unpackMantissa b = 0#_) := by
  simp only [UnpackedFloat.unpack]
  split <;> split <;> (try split)
  · simp_all [packedInf]
  · simp_all
    decide +kernel
  · simp_all [packedZeroInf]
  · simp_all
    apply packedFinite
    omega
  · simp_all
    apply packedFinite
    have h := (unpackExponent b).isLt
    simp [← BitVec.toNat_inj] at *
    omega

theorem infRaw (u : UInt64) : isInf u = true ↔ exponent u = 2047 ∧ fraction u = 0 := by
  change (Float.Model.pack (UnpackedFloat.unpack fmt u.toBitVec)).isInf = true ↔ _
  rw [infFields]
  simp only [decide_eq_true_eq, ← UInt64.toBitVec_inj, expBits, fracBits]
  simp [unpackExponent, unpackMantissa, ← BitVec.toNat_inj]
  omega

theorem isNormal_model (u : UInt64) :
    isNormal u = true ↔
      unpackExponent (spec := .binary64) u.toBitVec ≠ 0#11 ∧
      unpackExponent (spec := .binary64) u.toBitVec ≠ -1#11 := by
  simp only [isNormal, Bool.and_eq_true, bne_iff_ne, ne_eq, ← UInt64.toBitVec_inj, expBits]
  simp [unpackExponent, ← BitVec.toNat_inj]
  omega

theorem isSubnormal_model (u : UInt64) :
    isSubnormal u = true ↔
      unpackExponent (spec := .binary64) u.toBitVec = 0#11 ∧
      unpackMantissa (spec := .binary64) u.toBitVec ≠ 0#52 := by
  simp only [isSubnormal, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, ne_eq, ← UInt64.toBitVec_inj, expBits, fracBits]
  simp [unpackExponent, unpackMantissa, ← BitVec.toNat_inj]
  omega

theorem validModel (u : UInt64) : Valid u ↔ Format.binary64.Valid u.toBitVec := by
  have he : isNaN u = true ↔ unpackExponent (spec := fmt) u.toBitVec = -1#11 ∧
      unpackMantissa (spec := fmt) u.toBitVec ≠ 0#52 := by
    change (Float.Model.ofBits u).isNaN = true ↔ _
    rw [nanFields, decide_eq_true_eq]
    rfl
  constructor
  · intro h
    constructor
    intro e m
    rcases h with hn | rfl
    · exact Bool.noConfusion (hn.symm.trans (he.mpr ⟨e, m⟩))
    · decide +kernel
  · intro h
    cases hn : isNaN u
    · exact .inl hn
    · obtain ⟨e, m⟩ := he.mp hn
      exact .inr (UInt64.toBitVec_inj.mp (h.eq_packedNaN e m))

private theorem sign_neg (s : BitVec 1) :
    Sign.ofBitVec (s ^^^ 1#1) = -Sign.ofBitVec s := by
  have h : s = 0#1 ∨ s = 1#1 := by simp [← BitVec.toNat_inj]; omega
  rcases h with rfl | rfl <;> decide +kernel

theorem negUnpack (u : UInt64) :
    UnpackedFloat.unpack fmt (negRaw u).toBitVec =
      (UnpackedFloat.unpack fmt u.toBitVec).neg := by
  simp [UnpackedFloat.unpack, unpackExponent, unpackMantissa, unpackSign,
    negRaw, BitVec.extractLsb'_xor, sign_neg]
  split <;> split <;> (try split) <;> simp_all [UnpackedFloat.neg]

end Silmaril.Proofs.Prelude.IEEE754.Bits64
