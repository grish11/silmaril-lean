module

public import Silmaril.Machine.ArchFragment.X86.Fadd.Defs
public import Silmaril.Numeric.Ieee754.X87Extended80.Thms
public import Silmaril.Numeric.Ieee754.Std.Isa
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Silmaril.Proofs.Machine.ArchFragment.X86.Fadd.Arithmetic

/-! # Rounding the rational sum on the standard extended grid -/

public section

namespace Silmaril.Proofs.Machine.ArchFragment.X86.Fadd

open Silmaril.Machine.ArchFragment.X86.Fadd
open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Ieee754.Std

private theorem quantum {v : ℚ} (hl : 2 ^ 63 ≤ v) (hu : v < 2 ^ 64)
    {k : ℤ} (hk : -16445 ≤ k) :
    let x := v * 2 ^ k
    BinFormat.x87Extended.grid.qexpQ x = k ∧ BinFormat.x87Extended.gridUnbounded.qexpQ x = k := by
  intro x
  have hp : 0 < (2 : ℚ) ^ k := by positivity
  have hx : 0 < x := mul_pos (lt_of_lt_of_le (by positivity) hl) hp
  have hlog : Int.log 2 x = 63 + k := by
    apply Grid.log_eq_of_bounds hx
    · rw [zpow_add₀ (by norm_num)]
      exact mul_le_mul_of_nonneg_right hl hp.le
    · rw [show 63 + k + 1 = 64 + k by omega, zpow_add₀ (by norm_num)]
      exact mul_lt_mul_of_pos_right hu hp
  rw [Grid.qexpQ_eq _ hx, Grid.qexpQ_eq _ hx]
  change max (Int.log 2 x - 63) (-16445) = k ∧ Int.log 2 x - 63 = k
  omega

private theorem round_half (g : Grid) (s : Bool) (n : ℕ) (k : ℤ)
    (hq : g.qexpQ ((n : ℚ) / 2 * 2 ^ k) = k) :
    g.roundMagQ .nearestTiesToEven s ((n : ℚ) / 2 * 2 ^ k) = (halfEven n : ℚ) * 2 ^ k := by
  simp only [Grid.roundMagQ, hq, mul_div_cancel_right₀ _ (show (2 : ℚ) ^ k ≠ 0 by positivity)]
  let d := n / 2
  by_cases he : n % 2 = 0
  · have hn : (n : ℚ) = 2 * (d : ℚ) := by exact_mod_cast (show n = 2 * d by omega)
    have hd : halfEven n = d := by unfold halfEven; split <;> omega
    simp [hn, hd, pick_self]
  · have hn : (n : ℚ) = 2 * (d : ℚ) + 1 := by exact_mod_cast (show n = 2 * d + 1 by omega)
    have hf : ⌊(n : ℚ) / 2⌋₊ = d :=
      (Nat.floor_eq_iff (by positivity)).mpr ⟨by linarith, by linarith⟩
    have hc : ⌈(n : ℚ) / 2⌉₊ = d + 1 := by
      rw [Nat.ceil_eq_iff (by omega), Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      constructor <;> linarith
    rw [hf, hc]
    have ht : (n : ℚ) / 2 * 2 ^ k - d * 2 ^ k =
        (↑(d + 1) : ℚ) * 2 ^ k - (n : ℚ) / 2 * 2 ^ k := by rw [hn]; push_cast; ring
    simp only [pick, pickBy, ht, lt_self_iff_false, ↓reduceIte]
    by_cases hd : d % 2 = 0
    · simp [hd, halfEven, show n % 4 ≠ 3 by omega, d]
    · simp [hd, halfEven, show n % 4 = 3 by omega, d]

private theorem standard_round (s : Bool) {n : ℕ} (hl : 2 ^ 64 ≤ n) (hu : n ≤ 2 ^ 65 - 2)
    {k : ℤ} (hk : -16445 ≤ k) (hk' : k ≤ 16320) :
    roundQ .x87Extended .afterRounding .nearestTiesToEven s ((n : ℚ) / 2 * 2 ^ k) =
      (.fin s ((halfEven n : ℚ) * 2 ^ k), { inexact := n % 2 == 1 }) := by
  have lo : (2 : ℚ) ^ 64 ≤ n := by exact_mod_cast hl
  have hi : (n : ℚ) < 2 ^ 65 := by exact_mod_cast (show n < 2 ^ 65 by omega)
  obtain ⟨hq, hqu⟩ := quantum (v := (n : ℚ) / 2) (by linarith) (by linarith) hk
  obtain ⟨hml, hmu⟩ := half_bounds hl hu
  have hp : 0 < (2 : ℚ) ^ k := by positivity
  have hm : (halfEven n : ℚ) ≤ 2 ^ 64 - 1 := by
    have : (halfEven n : ℚ) + 1 ≤ 2 ^ 64 := by exact_mod_cast hmu
    linarith
  have hmax : (halfEven n : ℚ) * 2 ^ k ≤ BinFormat.x87Extended.maxFinite :=
    mul_le_mul hm (zpow_le_zpow_right₀ (by norm_num) hk') hp.le (by norm_num [BinFormat.x87Extended])
  have hmin : (2 : ℚ) ^ (-16382 : ℤ) ≤ (halfEven n : ℚ) * 2 ^ k := by
    calc
      _ ≤ (2 : ℚ) ^ (63 + k) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ ≤ _ := by rw [zpow_add₀ (by norm_num)]; gcongr; exact_mod_cast hml
  have hne : (halfEven n : ℚ) * 2 ^ k ≠ (n : ℚ) / 2 * 2 ^ k ↔ n % 2 = 1 := by
    rw [ne_eq, mul_left_inj' hp.ne', eq_div_iff_mul_eq (by norm_num)]
    norm_cast
    unfold halfEven
    split <;> omega
  simp only [roundQ, round_half _ s n k hq, round_half _ s n k hqu, not_lt.mpr hmax,
    Tiny, show BinFormat.x87Extended.emin = -16382 from rfl, Rat.cast_id, not_lt.mpr hmin, hne,
    beq_eq_decide, false_or, false_and, and_false, ↓reduceIte, decide_false]

private theorem exact_sum {a b : X87Extended80} (h : Operands a b) :
    exactAdd .nearestTiesToEven a.datum b.datum =
      .num a.sign ((↑(a.significand.toNat + b.significand.toNat) : ℚ) / 2 *
        2 ^ ((a.exponent : ℤ) - 16445)) := by
  obtain ⟨he, he', hb, hs, hma, hmb⟩ := h
  have ha := normal a he (by omega) hma
  have hb' := normal b (by omega) (by omega) hmb
  rw [X87Extended80.datum_finite a (by simp [ha]), X87Extended80.datum_finite b (by simp [hb']),
    hb, hs, max_eq_left he]
  let x := (a.significand.toNat : ℚ) * 2 ^ ((a.exponent : ℤ) - 16446)
  let y := (b.significand.toNat : ℚ) * 2 ^ ((a.exponent : ℤ) - 16446)
  have hx : 0 < x + y := by
    have : 0 < a.significand.toNat := by omega
    dsimp [x, y]
    positivity
  have hr : (↑(a.significand.toNat + b.significand.toNat) : ℚ) / 2 *
      2 ^ ((a.exponent : ℤ) - 16445) = x + y := by
    rw [show (a.exponent : ℤ) - 16445 = (a.exponent : ℤ) - 16446 + 1 by omega,
      zpow_add₀ (by norm_num), Nat.cast_add]
    dsimp [x, y]
    ring
  rw [hr]
  change ofSigned (Std.signed a.sign x + Std.signed a.sign y) _ = .num a.sign (x + y)
  cases a.sign <;> simp [-neg_add_rev, Std.signed, ofSigned, ← neg_add, hx.ne', hx,
    not_lt.mpr hx.le, abs_of_pos hx]

theorem sum_std {a b : X87Extended80} (h : Operands a b) :
    Isa.x87.add (X87.encoding .hardware) .nearestTiesToEven a.fields b.fields =
      ((sum a b).value.fields, { inexact := (sum a b).exc.pe }) := by
  let n := a.significand.toNat + b.significand.toNat
  let k := (a.exponent : ℤ) - 16445
  obtain ⟨hl, hu⟩ := bounds h
  obtain ⟨hml, hmu⟩ := half_bounds hl hu
  have hk : -16445 ≤ k := by omega
  have hk' : k ≤ 16320 := by have := h.2.1; omega
  have hq := (quantum (v := (halfEven n : ℚ)) (by exact_mod_cast hml) (by exact_mod_cast hmu) hk).1
  have hm : 0 < halfEven n := by exact lt_of_lt_of_le (by decide) hml
  have enc : X87.encode (.fin a.sign ((halfEven n : ℚ) * 2 ^ k)) = (sum a b).value.fields := by
    have hj : ¬ halfEven n < X87.jBit := not_lt.mpr hml
    have he : (k + 16383 + 63).toNat = a.exponent + 1 := by omega
    simp only [X87.encode, ite_eq_right (show (halfEven n : ℚ) * 2 ^ k ≠ 0 by positivity), hq,
      mul_div_cancel_right₀ _ (show (2 : ℚ) ^ k ≠ 0 by positivity), Nat.floor_natCast, hj,
      ↓reduceIte, he]
    exact (X87Extended80.fields_ofFields ⟨a.sign, a.exponent + 1, halfEven n⟩
      (by change a.exponent + 1 < 2 ^ 15; have := h.2.1; omega) hmu).symm
  have hd : deliverQ .x87Extended .afterRounding .nearestTiesToEven
      (exactAdd .nearestTiesToEven a.datum b.datum) =
      (.fin a.sign ((halfEven n : ℚ) * 2 ^ k), { inexact := n % 2 == 1 }) := by
    rw [exact_sum h, deliverQ, abs_of_nonneg (by positivity)]
    exact standard_round a.sign hl hu hk hk'
  unfold X87Extended80.datum at hd
  unfold Isa.add runOp
  simp only [X87.encoding, Isa.x87, hd, Datum.isNaN,
    Bool.false_eq_true, ↓reduceIte, enc]
  rfl

end Silmaril.Proofs.Machine.ArchFragment.X86.Fadd
