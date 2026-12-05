module

public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Reals.Defs
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Scalars.Thms
import Silmaril.Proofs.Logic.Temporal.TLA.Data.Tagged.Reals

/-! # Laws of the real embedding, real division and exact decimals -/

public section

namespace Silmaril.Logic.Temporal.TLA.Data.Tagged

universe u

namespace Value

theorem real_injective : Function.Injective (real.{u}) := RealProofs.real_injective

/-- Integer conservativity: an integral real is the tagged integer. -/
@[simp] theorem real_intCast (n : ℤ) : real.{u} (n : ℝ) = integer n := RealProofs.real_intCast n

theorem real_eq_integer_iff {r : ℝ} {n : ℤ} : real.{u} r = integer n ↔ r = n :=
  RealProofs.real_eq_integer_iff

theorem asReal_eq_some {x : Value.{u}} {r : ℝ} : x.asReal = some r ↔ real r = x :=
  decode_eq_some real_injective

@[simp] theorem asReal_real (r : ℝ) : (real.{u} r).asReal = some r := asReal_eq_some.mpr rfl

@[simp] theorem asReal_integer (n : ℤ) : (integer.{u} n).asReal = some (n : ℝ) :=
  RealProofs.decode_real_integer n

theorem real_ne_boolean (r : ℝ) (b : Bool) : real.{u} r ≠ boolean b :=
  RealProofs.real_ne_tagged (by decide) (by decide) _

theorem real_ne_set (r : ℝ) (s : SetData.{u}) : real.{u} r ≠ set s :=
  RealProofs.real_ne_tagged (by decide) (by decide) _

@[simp] theorem asReal_boolean (b : Bool) : (boolean.{u} b).asReal = none :=
  decode_eq_none fun ⟨r, h⟩ => real_ne_boolean r b h

@[simp] theorem asReal_set (s : SetData.{u}) : (set s).asReal = none :=
  decode_eq_none fun ⟨r, h⟩ => real_ne_set r s h

/-- A non-integral real is outside the integer operations' domain. -/
theorem asInt_real_of_not_integral {r : ℝ} (h : ∀ n : ℤ, (n : ℝ) ≠ r) :
    (real.{u} r).asInt = none :=
  RealProofs.asInt_real_of_not_integral h

variable (policy : Unspecified.{u})

theorem div_real (a b : ℝ) (hb : b ≠ 0) : div policy (real a) (real b) = real (a / b) := by
  simp [div, hb]

theorem div_integer (a b : ℤ) (hb : b ≠ 0) :
    div policy (integer a) (integer b) = real ((a : ℝ) / b) := by
  simp [div, hb]

/-- Division of integers is conservative when the quotient is an integer. -/
theorem div_integer_of_dvd (a b : ℤ) (hb : b ≠ 0) (h : b ∣ a) :
    div policy (integer a) (integer b) = integer (a / b) := by
  rw [div_integer policy a b hb, ← real_intCast, Int.cast_div h (by exact_mod_cast hb)]

theorem div_zero (x : Value.{u}) : div policy x (integer 0) = policy .div [x, integer 0] := by
  cases h : x.asReal <;> simp [div, h]

theorem div_bad_left {x y : Value.{u}} (h : x.asReal = none) :
    div policy x y = policy .div [x, y] := by
  simp [div, h]

theorem div_bad_right {x y : Value.{u}} (h : y.asReal = none) :
    div policy x y = policy .div [x, y] := by
  cases hx : x.asReal <;> simp [div, hx, h]

/-! ### Ordered-field operations on reals

Each operation computes in Mathlib's `ℝ` on two real operands, whether they
are integral, non-integral or mixed. -/

@[simp] theorem realAdd_real (a b : ℝ) : realAdd policy (real a) (real b) = real (a + b) := by
  simp [realAdd]

@[simp] theorem realSub_real (a b : ℝ) : realSub policy (real a) (real b) = real (a - b) := by
  simp [realSub]

@[simp] theorem realMul_real (a b : ℝ) : realMul policy (real a) (real b) = real (a * b) := by
  simp [realMul]

@[simp] theorem realNeg_real (a : ℝ) : realNeg policy (real a) = real (-a) := by
  simp [realNeg]

@[simp] theorem realLe_real (a b : ℝ) : realLe policy (real a) (real b) = ofProp (a ≤ b) := by
  simp [realLe]

@[simp] theorem realLt_real (a b : ℝ) : realLt policy (real a) (real b) = ofProp (a < b) :=
  RealProofs.realLt_real policy a b

/-- A mixed sum: the integer operand is the real `n`. -/
theorem realAdd_real_integer (a : ℝ) (n : ℤ) :
    realAdd policy (real a) (integer n) = real (a + n) := by
  rw [← real_intCast, realAdd_real]

theorem realMul_integer_real (n : ℤ) (a : ℝ) :
    realMul policy (integer n) (real a) = real (n * a) := by
  rw [← real_intCast, realMul_real]

/-- A mixed comparison: the integer operand is the real `n`. -/
theorem realLt_integer_real (n : ℤ) (a : ℝ) :
    realLt policy (integer n) (real a) = ofProp ((n : ℝ) < a) := by
  rw [← real_intCast, realLt_real]

theorem realLe_real_integer (a : ℝ) (n : ℤ) :
    realLe policy (real a) (integer n) = ofProp (a ≤ n) := by
  rw [← real_intCast, realLe_real]

/-! ### Integer conservativity

The real operations return the integer operations' results whenever the
operands are not two reals with a non-integral one. This covers two tagged
integers, where both compute the same integer or truth value, and every
operand pair with a non-real member, where both take the same policy branch. -/

theorem realAdd_eq_add {x y : Value.{u}}
    (h : ∀ a b, x.asReal = some a → y.asReal = some b → x.asInt.isSome ∧ y.asInt.isSome) :
    realAdd policy x y = add policy x y := RealProofs.realAdd_eq_add policy h

theorem realSub_eq_sub {x y : Value.{u}}
    (h : ∀ a b, x.asReal = some a → y.asReal = some b → x.asInt.isSome ∧ y.asInt.isSome) :
    realSub policy x y = sub policy x y := RealProofs.realSub_eq_sub policy h

theorem realMul_eq_mul {x y : Value.{u}}
    (h : ∀ a b, x.asReal = some a → y.asReal = some b → x.asInt.isSome ∧ y.asInt.isSome) :
    realMul policy x y = mul policy x y := RealProofs.realMul_eq_mul policy h

theorem realLe_eq_le {x y : Value.{u}}
    (h : ∀ a b, x.asReal = some a → y.asReal = some b → x.asInt.isSome ∧ y.asInt.isSome) :
    realLe policy x y = le policy x y := RealProofs.realLe_eq_le policy h

theorem realLt_eq_lt {x y : Value.{u}}
    (h : ∀ a b, x.asReal = some a → y.asReal = some b → x.asInt.isSome ∧ y.asInt.isSome) :
    realLt policy x y = lt policy x y := RealProofs.realLt_eq_lt policy h

theorem realNeg_eq_intNeg {x : Value.{u}} (h : ∀ a, x.asReal = some a → x.asInt.isSome) :
    realNeg policy x = intNeg policy x := RealProofs.realNeg_eq_intNeg policy h

@[simp] theorem realAdd_integer (a b : ℤ) :
    realAdd policy (integer a) (integer b) = integer (a + b) := by
  rw [realAdd_eq_add policy (by simp), add_integer]

@[simp] theorem realSub_integer (a b : ℤ) :
    realSub policy (integer a) (integer b) = integer (a - b) := by
  rw [realSub_eq_sub policy (by simp), sub_integer]

@[simp] theorem realMul_integer (a b : ℤ) :
    realMul policy (integer a) (integer b) = integer (a * b) := by
  rw [realMul_eq_mul policy (by simp), mul_integer]

@[simp] theorem realNeg_integer (a : ℤ) : realNeg policy (integer a) = integer (-a) := by
  rw [realNeg_eq_intNeg policy (by simp), intNeg_integer]

@[simp] theorem realLe_integer (a b : ℤ) :
    realLe policy (integer a) (integer b) = ofProp (a ≤ b) := by
  rw [realLe_eq_le policy (by simp), le_integer]

@[simp] theorem realLt_integer (a b : ℤ) :
    realLt policy (integer a) (integer b) = ofProp (a < b) := by
  rw [← real_intCast, ← real_intCast, realLt_real, Int.cast_lt]

/-! ### Fixed policy on non-real operands -/

theorem realAdd_bad_left {x y : Value.{u}} (h : x.asReal = none) :
    realAdd policy x y = policy .add [x, y] := by
  simp [realAdd, h]

theorem realAdd_bad_right {x y : Value.{u}} (h : y.asReal = none) :
    realAdd policy x y = policy .add [x, y] := by
  cases hx : x.asReal <;> simp [realAdd, hx, h]

theorem realSub_bad_left {x y : Value.{u}} (h : x.asReal = none) :
    realSub policy x y = policy .sub [x, y] := by
  simp [realSub, h]

theorem realMul_bad_right {x y : Value.{u}} (h : y.asReal = none) :
    realMul policy x y = policy .mul [x, y] := by
  cases hx : x.asReal <;> simp [realMul, hx, h]

theorem realNeg_bad {x : Value.{u}} (h : x.asReal = none) :
    realNeg policy x = policy .intNeg [x] := by
  simp [realNeg, h]

/-- The reference `a = b → TRUE` arm of `\leq`, for every value. -/
@[simp] theorem realLe_self (x : Value.{u}) : realLe policy x x = boolean true :=
  RealProofs.realLe_self policy x

theorem realLe_bad_left {x y : Value.{u}} (h : x.asReal = none) (hne : x ≠ y) :
    realLe policy x y = policy .le [x, y] := by
  simp [realLe, h, hne]

end Value

theorem SetData.mem_reals {x : Value.{u}} : reals.mem x ↔ ∃ r : ℝ, Value.real r = x := by
  simp only [reals, SetData.mem, ZFSet.mem_range]
  exact ⟨fun ⟨r, h⟩ => ⟨r.down, Value.code_injective h⟩, fun ⟨r, h⟩ => ⟨⟨r⟩, h ▸ rfl⟩⟩

/-- `Int ⊆ Real`, as in §18.4. -/
theorem SetData.integer_mem_reals (n : ℤ) : reals.mem (Value.integer.{u} n) :=
  mem_reals.mpr ⟨n, Value.real_intCast n⟩

namespace Decimal

/-- Normalization: trailing fractional zeroes do not change a decimal. -/
@[simp] theorem value_append_zero (whole : Nat) (digits : List Char) :
    value whole (digits ++ ['0']) = value whole digits :=
  RealProofs.value_append_zero whole digits

theorem value_zeros (whole k : Nat) : value whole (List.replicate k '0') = whole :=
  RealProofs.value_zeros whole k

theorem denominator_pos (digits : List Char) : 0 < denominator digits :=
  Nat.pow_pos (by decide)

end Decimal

/-- A decimal whose fractional digits are all zero is the tagged integer. -/
theorem Value.decimal_zeros (whole k : Nat) :
    decimal.{u} whole (List.replicate k '0') = integer whole := by
  rw [decimal, Decimal.value_zeros, Rat.cast_natCast, ← Int.cast_natCast, real_intCast]

/-- The decimal is the real quotient of its numerator and denominator numerals. -/
theorem Value.decimal_eq_div (policy : Unspecified.{u}) (whole : Nat) (digits : List Char) :
    decimal whole digits = div policy (integer (Decimal.numerator whole digits))
      (integer (Decimal.denominator digits)) := by
  rw [div_integer policy _ _ (by exact_mod_cast (Decimal.denominator_pos digits).ne')]
  simp [decimal, Decimal.value]

end Silmaril.Logic.Temporal.TLA.Data.Tagged
