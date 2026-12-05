module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Reals.Power.Defs
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Reals.Thms
import Silmaril.Proofs.Logic.Temporal.TLA.Data.Tagged.Reals.Power

/-! # What Fig. 18.5b determines about `^`

The printed choice predicate has no witness, so read literally it fixes no
value of `a ^ b`. Its first three conjuncts alone are satisfiable, by
Mathlib's `Real.rpow`, and they determine `a ^ n` for every real `a` and
natural `n` except `0 ^ 0`, which lies outside the domain. `Value.realPow`
returns exactly these values. -/

public section

namespace Silmaril.Logic.Temporal.TLA.Data.Tagged

namespace ProtoReals

/-- The monotonicity conjunct contradicts `f[r, 1] = r` and additivity at
integer exponents: they force `f[1/2, 1] = 1/2` and `f[1/2, 2] = 1/4`, and
monotonicity requires `1/2 ≤ 1/4`. Each point used is in the reference
domain, so no function on that domain meets the printed predicate. -/
theorem not_powMonotone {f : ℝ → ℝ → ℝ} (one : ∀ r, f r 1 = r)
    (add : ∀ r, r ≠ 0 → ∀ m n : ℤ, f r ((m : ℝ) + n) = f r m * f r n) : ¬ PowMonotone f :=
  Proofs.not_powMonotone one add

theorem not_exists_powAlgebra_powMonotone : ¬ ∃ f, PowAlgebra f ∧ PowMonotone f :=
  fun ⟨_, hf, mono⟩ => not_powMonotone hf.one hf.add mono

/-- The four algebraic conjuncts are consistent: Mathlib's real power meets them. -/
theorem powAlgebra_rpow : PowAlgebra (fun a b : ℝ => a ^ b) := Proofs.powAlgebra_rpow

/-- `f[r, 1] = r`, additivity at integer exponents and `f[0, r] = 0` for
`r > 0` determine every natural power except `0 ^ 0`. -/
theorem natPow_of_one_add_zero {f : ℝ → ℝ → ℝ} (one : ∀ r, f r 1 = r)
    (add : ∀ r, r ≠ 0 → ∀ m n : ℤ, f r ((m : ℝ) + n) = f r m * f r n)
    (zero : ∀ r, 0 < r → f 0 r = 0) (a : ℝ) (n : ℕ) (h : a ≠ 0 ∨ n ≠ 0) :
    f a n = a ^ n :=
  Proofs.natPow_of_one_add_zero one add zero a n h

theorem PowAlgebra.natPow {f : ℝ → ℝ → ℝ} (hf : PowAlgebra f) (a : ℝ) (n : ℕ)
    (h : a ≠ 0 ∨ n ≠ 0) : f a n = a ^ n :=
  natPow_of_one_add_zero hf.one hf.add hf.zero a n h

theorem powDomain_natCast {a : ℝ} {n : ℕ} (h : a ≠ 0 ∨ n ≠ 0) : PowDomain a n :=
  Proofs.powDomain_natCast h

/-- `0 ^ b` for `b ≤ 0`, including `0 ^ 0`, is outside the reference domain. -/
theorem not_powDomain_zero {b : ℝ} (h : b ≤ 0) : ¬ PowDomain 0 b :=
  Proofs.not_powDomain_zero h

end ProtoReals

namespace Value

universe u

variable (policy : Unspecified.{u})

/-- Reference agreement: where `realPow` computes, its result is `f[a, n]` for
every `f` satisfying the determining conjuncts of Fig. 18.5b. -/
theorem realPow_eq_of_one_add_zero {f : ℝ → ℝ → ℝ} (one : ∀ r, f r 1 = r)
    (add : ∀ r, r ≠ 0 → ∀ m n : ℤ, f r ((m : ℝ) + n) = f r m * f r n)
    (zero : ∀ r, 0 < r → f 0 r = 0) (a : ℝ) (n : ℕ) (h : a ≠ 0 ∨ n ≠ 0) :
    realPow policy (real a) (integer n) = real (f a n) := by
  rw [realPow_real_natCast policy a n h, ProtoReals.natPow_of_one_add_zero one add zero a n h]

/-- On its slice, `realPow` agrees with Mathlib's real power `Real.rpow`. -/
theorem realPow_eq_rpow (a : ℝ) (n : ℕ) (h : a ≠ 0 ∨ n ≠ 0) :
    realPow policy (real a) (integer n) = real (a ^ (n : ℝ)) := by
  rw [realPow_real_natCast policy a n h, Real.rpow_natCast]

end Value

end Silmaril.Logic.Temporal.TLA.Data.Tagged
