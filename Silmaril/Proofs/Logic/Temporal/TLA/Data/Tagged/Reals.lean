module

public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Reals.Defs
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Scalars.Thms

public section

namespace Silmaril.Logic.Temporal.TLA.Data.Tagged.RealProofs

universe u

theorem lt_of_mem_realCode {r : ℝ} {q : ℚ}
    (h : natCode.{u} (Encodable.encode q) ∈ realCode.{u} r) : (q : ℝ) < r := by
  obtain ⟨⟨⟨p, hp⟩⟩, hpq⟩ := ZFSet.mem_range.mp h
  have : p = q := Encodable.encode_injective (natCode_injective hpq)
  exact this ▸ hp

theorem mem_realCode {r : ℝ} {q : ℚ} (h : (q : ℝ) < r) :
    natCode.{u} (Encodable.encode q) ∈ realCode.{u} r :=
  ZFSet.mem_range.mpr ⟨⟨⟨q, h⟩⟩, rfl⟩

theorem realCode_injective : Function.Injective (realCode.{u}) := by
  intro r s h
  have below : ∀ {a b : ℝ}, realCode.{u} a = realCode.{u} b → ∀ q : ℚ, (q : ℝ) < a → (q : ℝ) < b :=
    fun hab q hq => lt_of_mem_realCode (hab ▸ mem_realCode hq)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨q, hrq, hqs⟩ := exists_rat_btwn hlt
    exact absurd (below h.symm q hqs) (not_lt.mpr hrq.le)
  · obtain ⟨q, hsq, hqr⟩ := exists_rat_btwn hlt
    exact absurd (below h q hqr) (not_lt.mpr hsq.le)

theorem real_of_integral {r : ℝ} (h : (⌊r⌋ : ℝ) = r) : Value.real.{u} r = Value.integer ⌊r⌋ := by
  simp [Value.real, h]

theorem real_of_not_integral {r : ℝ} (h : (⌊r⌋ : ℝ) ≠ r) :
    Value.real.{u} r = Value.tagged .real (realCode r) := by
  simp [Value.real, h]

theorem real_injective : Function.Injective (Value.real.{u}) := by
  intro r s h
  by_cases hr : (⌊r⌋ : ℝ) = r <;> by_cases hs : (⌊s⌋ : ℝ) = s
  · rw [real_of_integral hr, real_of_integral hs] at h
    rw [← hr, ← hs, Value.integer_injective h]
  · rw [real_of_integral hr, real_of_not_integral hs] at h
    exact Kind.noConfusion (Value.tagged_inj.mp h).1
  · rw [real_of_not_integral hr, real_of_integral hs] at h
    exact Kind.noConfusion (Value.tagged_inj.mp h).1
  · rw [real_of_not_integral hr, real_of_not_integral hs] at h
    exact realCode_injective (Value.tagged_inj.mp h).2

theorem real_intCast (n : ℤ) : Value.real.{u} (n : ℝ) = Value.integer n := by
  rw [real_of_integral (by rw [Int.floor_intCast]), Int.floor_intCast]

theorem real_ne_tagged {r : ℝ} {k : Kind} (hk : k ≠ .integer) (hk' : k ≠ .real) (a : ZFSet.{u}) :
    Value.real.{u} r ≠ Value.tagged k a := by
  intro h
  by_cases hr : (⌊r⌋ : ℝ) = r
  · rw [real_of_integral hr] at h
    exact hk (Value.tagged_inj.mp h).1.symm
  · rw [real_of_not_integral hr] at h
    exact hk' (Value.tagged_inj.mp h).1.symm

theorem real_eq_integer_iff {r : ℝ} {n : ℤ} : Value.real.{u} r = Value.integer n ↔ r = n :=
  ⟨fun h => real_injective (h.trans (real_intCast n).symm), fun h => h ▸ real_intCast n⟩

theorem decode_real_integer (n : ℤ) : (Value.integer.{u} n).asReal = some (n : ℝ) :=
  (decode_eq_some real_injective).mpr (real_intCast n)

theorem asInt_real_of_not_integral {r : ℝ} (h : ∀ n : ℤ, (n : ℝ) ≠ r) :
    (Value.real.{u} r).asInt = none :=
  decode_eq_none fun ⟨n, hn⟩ => h n (real_eq_integer_iff.mp hn.symm).symm

theorem digitsValue_append_zero (digits : List Char) :
    Decimal.digitsValue (digits ++ ['0']) = 10 * Decimal.digitsValue digits := by
  simp [Decimal.digitsValue, List.foldl_append]

theorem value_append_zero (whole : Nat) (digits : List Char) :
    Decimal.value whole (digits ++ ['0']) = Decimal.value whole digits := by
  simp only [Decimal.value, Decimal.numerator, Decimal.denominator, digitsValue_append_zero,
    List.length_append, List.length_singleton, pow_succ]
  push_cast
  field_simp

theorem value_zeros (whole k : Nat) : Decimal.value whole (List.replicate k '0') = whole := by
  induction k with
  | zero => simp [Decimal.value, Decimal.numerator, Decimal.denominator, Decimal.digitsValue]
  | succ k ih => rw [List.replicate_succ', value_append_zero, ih]

end Silmaril.Logic.Temporal.TLA.Data.Tagged.RealProofs
