module

public import Silmaril.Prelude.IEEE754.Defs
public import Silmaril.Prelude.IEEE754.Bits64.Thms

/-! # Canonical NaN and signed special values -/

public section

namespace Silmaril.IEEE754

namespace Real

@[simp] theorem neg_bits (a : Real) : (-a).bits = a.bits ^^^ negZero.bits := rfl

@[simp] theorem neg_neg (a : Real) : -(-a) = a := by
  cases a
  simp [Neg.neg, SQLite.Relational.Real.neg]

theorem signed_zeros : zero ≠ negZero ∧ -zero = negZero ∧ -negZero = zero := by
  decide +kernel

theorem signed_infinities : -infinity = negInfinity ∧ -negInfinity = infinity := by
  decide +kernel

theorem infinity_div_zero :
    infinity / zero = some infinity ∧ infinity / negZero = some negInfinity := by
  decide +kernel

theorem infinity_sub_self : infinity - infinity = none := by decide +kernel

end Real

namespace Real?

@[simp] theorem nan_bits : nan.bits = Bits64.canonicalNaN := rfl
@[simp] theorem real_bits (r : Real) : (real r).bits = r.bits := rfl
@[simp] theorem bits_ofBits (u : UInt64) : (ofBits u).bits = Bits64.normalize u := rfl

theorem bits_injective : Function.Injective Real?.bits := fun ⟨_, _⟩ ⟨_, _⟩ h => by
  cases h
  rfl

@[simp] theorem ofBits_bits (x : Real?) : ofBits x.bits = x :=
  bits_injective (Bits64.normalize_of_valid x.valid)

theorem ofBits_eq_nan (u : UInt64) : ofBits u = nan ↔ Bits64.isNaN u = true :=
  ⟨fun h => (Bits64.normalize_eq_canonicalNaN_iff u).mp (congrArg bits h),
    fun h => bits_injective ((Bits64.normalize_eq_canonicalNaN_iff u).mpr h)⟩

@[simp] theorem ofBits?_bits (x : Real?) : ofBits? x.bits = some x := by
  simp [ofBits?, x.valid]

theorem ofBits?_eq_some (u : UInt64) (x : Real?) : ofBits? u = some x ↔ u = x.bits := by
  refine ⟨?_, fun h => h ▸ ofBits?_bits x⟩
  intro h
  unfold ofBits? at h; split at h <;> cases h; rfl

theorem ofBits?_eq_none (u : UInt64) : ofBits? u = none ↔ Bits64.isNoncanonicalNaN u = true := by
  simp [ofBits?, ← Bits64.not_valid_iff]

@[simp] theorem toOption_nan : nan.toOption = none := by
  simp [toOption, nan, Real.ofBits]

@[simp] theorem toOption_real (r : Real) : (real r).toOption = some r := by
  simp [toOption, real, Real.ofBits, show Bits64.isNaN r.bits = false from r.notNaN]

@[simp] theorem toOption_ofOption (x : Option Real) : (ofOption x).toOption = x := by
  cases x <;> simp [ofOption]

/-- Checking for NaN and re-encoding loses only noncanonical NaN bits. -/
theorem ofOption_ofBits (u : UInt64) : ofOption (Real.ofBits u) = ofBits u := by
  cases h : Bits64.isNaN u <;> simp [Real.ofBits, ofOption, real, nan, ofBits, Bits64.normalize, h]

@[simp] theorem ofOption_toOption (x : Real?) : ofOption x.toOption = x :=
  (ofOption_ofBits x.bits).trans (ofBits_bits x)

@[simp] theorem toOption_ofBits (u : UInt64) : (ofBits u).toOption = Real.ofBits u := by
  rw [← ofOption_ofBits, toOption_ofOption]

theorem toOption_eq_none (x : Real?) : x.toOption = none ↔ x = nan :=
  ⟨fun h => (ofOption_toOption x).symm.trans (congrArg ofOption h), fun h => h ▸ toOption_nan⟩

theorem toOption_lift (op : Real → Real → Option Real) (a b : Real?) :
    (lift op a b).toOption = SQLite.Relational.Real.lift op a.toOption b.toOption :=
  toOption_ofOption _

theorem neg_bits (a : Real?) : (-a).bits = Bits64.neg a.bits := rfl
theorem add_bits (a b : Real?) : (a + b).bits = Bits64.add a.bits b.bits := rfl
theorem sub_bits (a b : Real?) : (a - b).bits = Bits64.sub a.bits b.bits := rfl
theorem mul_bits (a b : Real?) : (a * b).bits = Bits64.mul a.bits b.bits := rfl
theorem div_bits (a b : Real?) : (a / b).bits = Bits64.div a.bits b.bits := rfl

@[simp] theorem toOption_neg (a : Real?) : (-a).toOption = -a.toOption := by
  change (ofBits _).toOption = Option.map Real.neg a.toOption
  rw [toOption_ofBits]
  cases h : Bits64.isNaN a.bits <;> simp [toOption, Real.ofBits, Real.neg, h]

theorem toOption_binary (op : UInt64 → UInt64 → UInt64) (a b : Real?) :
    (binary op a b).toOption = SQLite.Relational.Real.lift
      (fun x y => Real.ofBits (op x.bits y.bits)) a.toOption b.toOption := by
  cases ha : Bits64.isNaN a.bits <;> cases hb : Bits64.isNaN b.bits <;>
    simp [binary, Bits64.binary, toOption, SQLite.Relational.Real.lift, ha, hb, Real.ofBits]
  exact toOption_ofBits (op a.bits b.bits)

@[simp] theorem toOption_add (a b : Real?) : (a + b).toOption = a.toOption + b.toOption :=
  toOption_binary Bits64.addRaw a b

@[simp] theorem toOption_sub (a b : Real?) : (a - b).toOption = a.toOption - b.toOption :=
  toOption_binary Bits64.subRaw a b

@[simp] theorem toOption_mul (a b : Real?) : (a * b).toOption = a.toOption * b.toOption :=
  toOption_binary Bits64.mulRaw a b

@[simp] theorem toOption_div (a b : Real?) : (a / b).toOption = a.toOption / b.toOption :=
  toOption_binary Bits64.divRaw a b

end Real?

namespace Binary64
export Real? (ofOption_toOption toOption_ofOption ofBits_bits toOption_lift)
end Binary64

end Silmaril.IEEE754
