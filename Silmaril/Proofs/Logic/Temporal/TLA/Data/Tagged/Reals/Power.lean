module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Reals.Power.Defs

public section

namespace Silmaril.Logic.Temporal.TLA.Data.Tagged.ProtoReals.Proofs

theorem not_powMonotone {f : ℝ → ℝ → ℝ} (one : ∀ r, f r 1 = r)
    (add : ∀ r, r ≠ 0 → ∀ m n : ℤ, f r ((m : ℝ) + n) = f r m * f r n) : ¬ PowMonotone f := by
  intro mono
  have two : f (1 / 2) 2 = 1 / 4 := by
    have := add (1 / 2) (by norm_num) 1 1
    norm_num [one] at this
    exact this
  have := mono (1 / 2) (by norm_num) 1 2 (by norm_num) (by norm_num) (by norm_num)
  rw [one, two] at this
  norm_num at this

theorem powAlgebra_rpow : PowAlgebra (fun a b : ℝ => a ^ b) where
  one := Real.rpow_one
  add r hr m n := by
    rw [← Int.cast_add, Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, zpow_add₀ hr]
  zero _ hr := Real.zero_rpow hr.ne'
  mul _ hr s t := Real.rpow_mul hr.le s t

theorem natPow_of_one_add_zero {f : ℝ → ℝ → ℝ} (one : ∀ r, f r 1 = r)
    (add : ∀ r, r ≠ 0 → ∀ m n : ℤ, f r ((m : ℝ) + n) = f r m * f r n)
    (zero : ∀ r, 0 < r → f 0 r = 0) (a : ℝ) (n : ℕ) (h : a ≠ 0 ∨ n ≠ 0) :
    f a n = a ^ n := by
  by_cases ha : a = 0
  · have hn : n ≠ 0 := h.resolve_left (not_not.mpr ha)
    subst ha
    rw [zero _ (by exact_mod_cast Nat.pos_of_ne_zero hn), zero_pow hn]
  · have base : f a 0 = 1 := by
      have := add a ha 1 0
      simp only [Int.cast_one, Int.cast_zero, add_zero, one] at this
      exact (mul_eq_left₀ ha).mp this.symm
    induction n with
    | zero => simpa using base
    | succ n ih =>
      have := add a ha n 1
      simp only [Int.cast_natCast, Int.cast_one, one] at this
      rw [Nat.cast_succ, this, ih (.inl ha), pow_succ]

theorem powDomain_natCast {a : ℝ} {n : ℕ} (h : a ≠ 0 ∨ n ≠ 0) : PowDomain a n := by
  by_cases ha : a = 0
  · exact .inr (.inl (by exact_mod_cast Nat.pos_of_ne_zero (h.resolve_left (not_not.mpr ha))))
  · exact .inr (.inr ⟨ha, n, by simp⟩)

theorem not_powDomain_zero {b : ℝ} (h : b ≤ 0) : ¬ PowDomain 0 b := by
  rintro (h' | h' | ⟨h', _⟩)
  · exact lt_irrefl _ h'
  · exact absurd h' (not_lt.mpr h)
  · exact h' rfl

end Silmaril.Logic.Temporal.TLA.Data.Tagged.ProtoReals.Proofs
