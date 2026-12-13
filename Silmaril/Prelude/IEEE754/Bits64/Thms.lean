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

theorem isZero_iff (u : UInt64) :
    isZero u = true ↔ u = 0 ∨ u = 0x8000000000000000 := by
  simp [isZero, isPosZero, isNegZero]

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

end Silmaril.IEEE754.Bits64
