module

import Silmaril.Prelude.LocatedLayout.Alignment.Defs

public section
namespace Silmaril.Proofs.Prelude.LocatedLayout

theorem pow2 (i j : Nat) :
    Nat.lcm (2^i) (2^j) = max (2^i) (2^j) ∧ Nat.gcd (2^i) (2^j) = min (2^i) (2^j) := by
  rcases Nat.le_total (2^i) (2^j) with h | h
  · have d := (Nat.pow_dvd_pow_iff_pow_le_pow (by decide : 0 < 2)).mpr h
    rw [Nat.max_eq_right h, Nat.min_eq_left h]
    exact ⟨Nat.lcm_eq_right_iff_dvd.mpr d, Nat.gcd_eq_left_iff_dvd.mpr d⟩
  · have d := (Nat.pow_dvd_pow_iff_pow_le_pow (by decide : 0 < 2)).mpr h
    rw [Nat.max_eq_left h, Nat.min_eq_right h]
    exact ⟨Nat.lcm_eq_left_iff_dvd.mpr d, Nat.gcd_eq_right_iff_dvd.mpr d⟩

end Silmaril.Proofs.Prelude.LocatedLayout
