module

public import Silmaril.Prelude.IEEE754.Bits64.Defs
import Silmaril.Proofs.Prelude.IEEE754.Bits64.Fields

/-! # Bridges to Lean's logical binary64 model -/

public section

namespace Silmaril.IEEE754.Bits64

theorem isNaN_model (u : UInt64) : isNaN u = (Float.Model.ofBits u).isNaN := rfl
theorem isInf_model (u : UInt64) : isInf u = (Float.Model.ofBits u).isInf := rfl
theorem isFinite_model (u : UInt64) : isFinite u = (Float.Model.ofBits u).isFinite := rfl

theorem isFinite_iff (u : UInt64) :
    isFinite u = true ↔ isNaN u = false ∧ isInf u = false := by
  rw [isFinite_model, isNaN_model, isInf_model]
  unfold Float.Model.isFinite Float.Model.isNaN Float.Model.isInf
  cases (Float.Model.ofBits u).unpack <;>
    simp [Float.Model.UnpackedFloat.isFinite, Float.Model.UnpackedFloat.isNaN, Float.Model.UnpackedFloat.isInf]

theorem model_nan_fields (u : UInt64) :
    (Float.Model.ofBits u).isNaN =
    decide (u.toBitVec.extractLsb' 52 11 = -1#11 ∧ u.toBitVec.extractLsb' 0 52 ≠ 0#52) :=
  Proofs.Prelude.IEEE754.Bits64.nanFields u

theorem isNaN_fields (u : UInt64) :
    isNaN u = true ↔ exponent u = 0x7ff ∧ fraction u ≠ 0 :=
  Proofs.Prelude.IEEE754.Bits64.fields u

theorem isInf_fields (u : UInt64) :
    isInf u = true ↔ exponent u = 0x7ff ∧ fraction u = 0 :=
  Proofs.Prelude.IEEE754.Bits64.infRaw u

theorem isFinite_fields (u : UInt64) : isFinite u = true ↔ exponent u ≠ 0x7ff := by
  rw [isFinite_iff]
  grind [isNaN_fields, isInf_fields]

@[simp] theorem canonicalNaN_isNaN : isNaN canonicalNaN = true := by decide +kernel

theorem isCanonicalNaN_iff (u : UInt64) :
    isCanonicalNaN u = true ↔ u = canonicalNaN := by simp [isCanonicalNaN]

theorem isNoncanonicalNaN_iff (u : UInt64) :
    isNoncanonicalNaN u = true ↔ isNaN u = true ∧ u ≠ canonicalNaN := by
  simp [isNoncanonicalNaN]

theorem isQuietNaN_iff (u : UInt64) :
    isQuietNaN u = true ↔ isNaN u = true ∧ quietBit u = true := by simp [isQuietNaN]

theorem isSignalingNaN_iff (u : UInt64) :
    isSignalingNaN u = true ↔ isNaN u = true ∧ quietBit u = false := by simp [isSignalingNaN]

theorem isNormal_iff (u : UInt64) :
    isNormal u = true ↔ exponent u ≠ 0 ∧ exponent u ≠ 0x7ff := by simp [isNormal]

theorem isSubnormal_iff (u : UInt64) :
    isSubnormal u = true ↔ exponent u = 0 ∧ fraction u ≠ 0 := by simp [isSubnormal]

open Float.Model.UnpackedFloat in
theorem isNormal_model (u : UInt64) :
    isNormal u = true ↔
      unpackExponent (spec := .binary64) u.toBitVec ≠ 0#11 ∧
      unpackExponent (spec := .binary64) u.toBitVec ≠ -1#11 :=
  Proofs.Prelude.IEEE754.Bits64.isNormal_model u

open Float.Model.UnpackedFloat in
theorem isSubnormal_model (u : UInt64) :
    isSubnormal u = true ↔
      unpackExponent (spec := .binary64) u.toBitVec = 0#11 ∧
      unpackMantissa (spec := .binary64) u.toBitVec ≠ 0#52 :=
  Proofs.Prelude.IEEE754.Bits64.isSubnormal_model u

theorem isZero_iff (u : UInt64) :
    isZero u = true ↔ u = 0 ∨ u = 0x8000000000000000 := by
  simp [isZero, isPosZero, isNegZero]

/-- The accepted words are exactly the valid encodings of Lean's model. -/
theorem valid_model (u : UInt64) : Valid u ↔ Float.Model.Format.binary64.Valid u.toBitVec :=
  Proofs.Prelude.IEEE754.Bits64.validModel u

/-- Raw sign flip implements negation on unpacked values, retaining payload bits. -/
theorem negRaw_model (u : UInt64) :
    Float.Model.UnpackedFloat.unpack .binary64 (negRaw u).toBitVec =
      (Float.Model.UnpackedFloat.unpack .binary64 u.toBitVec).neg :=
  Proofs.Prelude.IEEE754.Bits64.negUnpack u

@[simp] theorem negRaw_negRaw (u : UInt64) : negRaw (negRaw u) = u := by
  simp [negRaw, UInt64.xor_assoc]

theorem addRaw_model (a b : UInt64) :
    addRaw a b = (Float.Model.ofBits a + Float.Model.ofBits b).toBits := rfl

theorem subRaw_model (a b : UInt64) :
    subRaw a b = (Float.Model.ofBits a - Float.Model.ofBits b).toBits := rfl

theorem mulRaw_model (a b : UInt64) :
    mulRaw a b = (Float.Model.ofBits a * Float.Model.ofBits b).toBits := rfl

theorem divRaw_model (a b : UInt64) :
    divRaw a b = (Float.Model.ofBits a / Float.Model.ofBits b).toBits := rfl

@[simp] theorem normalize_of_valid {u : UInt64} (h : Valid u) : normalize u = u := by
  rcases h with h | rfl <;> simp [normalize, *]

theorem normalize_eq_canonicalNaN_iff (u : UInt64) :
    normalize u = canonicalNaN ↔ isNaN u = true := by
  unfold normalize
  split <;> simp_all
  intro h; subst u; simp_all

theorem normalize_eq_self_iff (u : UInt64) : normalize u = u ↔ Valid u :=
  ⟨fun h => h ▸ normalize_valid u, normalize_of_valid⟩

@[simp] theorem normalize_normalize (u : UInt64) : normalize (normalize u) = normalize u :=
  normalize_of_valid (normalize_valid u)

theorem not_valid_iff (u : UInt64) : ¬ Valid u ↔ isNoncanonicalNaN u = true := by
  simp [Valid, isNoncanonicalNaN_iff]

@[simp] theorem isNaN_negRaw (u : UInt64) : isNaN (negRaw u) = isNaN u := by
  change (Float.Model.ofBits (u ^^^ 0x8000000000000000)).isNaN = (Float.Model.ofBits u).isNaN
  rw [model_nan_fields, model_nan_fields]
  simp [BitVec.extractLsb'_xor]

end Silmaril.IEEE754.Bits64
