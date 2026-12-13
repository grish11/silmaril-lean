module

public import Silmaril.Prelude.IEEE754.Defs

/-! # Canonical NaN and signed special values -/

public section

namespace Silmaril.IEEE754

@[simp] theorem Binary64.ofOption_toOption (x : Binary64) : ofOption x.toOption = x := by
  cases x <;> rfl

@[simp] theorem Binary64.toOption_ofOption (x : Option Real) : (ofOption x).toOption = x := by
  cases x <;> rfl

@[simp] theorem Binary64.ofBits_bits (x : Binary64) : ofBits x.bits = x := by
  cases x with
  | nan => decide +kernel
  | real r => simp [ofBits, bits, Real.ofBits, r.notNaN, ofOption]

/-- The total operations and their checked versions agree under the isomorphism. -/
theorem Binary64.toOption_lift (op : Real → Real → Option Real) (a b : Binary64) :
    (lift op a b).toOption = SQLite.Relational.Real.lift op a.toOption b.toOption :=
  toOption_ofOption _

namespace Real

@[simp] theorem neg_bits (a : Real) : (-a).bits = a.bits ^^^ negZero.bits := rfl

@[simp] theorem neg_neg (a : Real) : -(-a) = a := by
  cases a
  simp [Neg.neg, SQLite.Relational.Real.neg, UInt64.xor_assoc]

theorem signed_zeros : zero ≠ negZero ∧ -zero = negZero ∧ -negZero = zero := by
  decide +kernel

theorem signed_infinities : -infinity = negInfinity ∧ -negInfinity = infinity := by
  decide +kernel

theorem infinity_div_zero :
    infinity / zero = some infinity ∧ infinity / negZero = some negInfinity := by
  decide +kernel

theorem infinity_sub_self : infinity - infinity = none := by decide +kernel

end Real
end Silmaril.IEEE754
