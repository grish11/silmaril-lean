module

public import Silmaril.Machine.ArchFragment.X86.Fadd.Defs
public import Silmaril.X86.Features.Ext.X87.Extended80.Thms

/-! # A 65-bit exact sum and its one-bit rounding in the local x87 executor -/

public section

namespace Silmaril.Proofs.Machine.ArchFragment.X86.Fadd

open Silmaril.Machine.ArchFragment.X86.Fadd
open Silmaril.Numeric.Ieee754 (X87Extended80)
open Silmaril.X86.Features.Fpu

theorem bounds {a b : X87Extended80} (h : Operands a b) :
    let n := a.significand.toNat + b.significand.toNat
    2 ^ 64 ≤ n ∧ n ≤ 2 ^ 65 - 2 := by
  obtain ⟨_, _, _, _, ha, hb⟩ := h
  have := a.significand.toNat_lt
  have := b.significand.toNat_lt
  dsimp only
  omega

theorem increment_even (mode : RC) (s : Bool) {n : Nat} (h : n % 2 = 0) :
    increment mode s n = false := by
  cases mode <;> simp [increment, h, show n % 4 ≠ 3 by omega]

theorem half_bounds (mode : RC) (s : Bool) {n : Nat} (hl : 2 ^ 64 ≤ n) (hu : n ≤ 2 ^ 65 - 2) :
    2 ^ 63 ≤ roundedHalf mode s n ∧ roundedHalf mode s n < 2 ^ 64 := by
  by_cases he : n % 2 = 0
  · simp only [roundedHalf, increment_even mode s he, Bool.false_eq_true, ↓reduceIte]
    omega
  · unfold roundedHalf
    split <;> omega

theorem half_flags (mode : RC) (s : Bool) (n : Nat) :
    (roundedHalf mode s n * 2 ≠ n ↔ n % 2 = 1) ∧
    (increment mode s n = true ↔ roundedHalf mode s n * 2 > n) := by
  by_cases he : n % 2 = 0
  · simp [roundedHalf, increment_even mode s he, he, show n / 2 * 2 = n by omega]
  · cases hi : increment mode s n <;> simp [roundedHalf, hi] <;> omega

private theorem round_one (mode : RC) (s : Bool) (n : Nat) (e : Int) :
    roundAt mode s n e false (e + 1) =
      ⟨roundedHalf mode s n, e + 1, n % 2 == 1, increment mode s n⟩ := by
  have hi : (n % 2 != 0) = (n % 2 == 1) := by
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne, beq_iff_eq]
    omega
  have hu : (decide (n % 2 > 1) || (n % 2 == 1 && n / 2 % 2 == 1)) = (n % 4 == 3) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    omega
  cases mode <;> simp [roundAt, Nat.shiftRight_eq_div_pow, hi, hu, roundedHalf, increment]

private theorem round_sum (mode : RC) (s : Bool) {n E : Nat} (hl : 2 ^ 64 ≤ n) (hu : n ≤ 2 ^ 65 - 2)
    (he : 1 ≤ E) (he' : E ≤ 32765) :
    roundExt 64 mode s n ((E : Int) - 16446) false {} =
      ⟨(X87Extended80.pack s (E + 1) (roundedHalf mode s n)).toBits,
        { pe := n % 2 == 1 }, increment mode s n, false⟩ := by
  obtain ⟨hql, hqu⟩ := half_bounds mode s hl hu
  have hn : bitlen n = 65 := by
    rw [bitlen, ite_eq_right (by omega), (Nat.log2_eq_iff (k := 64) (by omega)).mpr ⟨hl, by omega⟩]
  have hq : bitlen (roundedHalf mode s n) = 64 := by
    rw [bitlen, ite_eq_right (by omega), (Nat.log2_eq_iff (k := 63) (by omega)).mpr ⟨hql, hqu⟩]
  let e := (E : Int) - 16446
  have hk : lead n e - (64 : Nat) + 1 = e + 1 := by simp [lead, hn]; omega
  have hmin : (Fmt.ext 64).kmin ≤ e + 1 := by unfold Fmt.kmin Fmt.ext; dsimp; omega
  have hL : lead (roundedHalf mode s n) (e + 1) = (E : Int) - 16382 := by simp [lead, hq, e]; omega
  have hr : round (Fmt.ext 64) mode s n e false =
      .finite ⟨roundedHalf mode s n, e + 1, n % 2 == 1, increment mode s n⟩ false := by
    simp only [Silmaril.X86.Features.Fpu.round, show (Fmt.ext 64).p = 64 from rfl, hk,
      max_eq_left hmin, round_one, hL]
    simp [Fmt.ext, show ¬ (E : Int) - 16382 < -16382 by omega,
      show ¬ (E : Int) - 16382 > 16383 by omega]
  rw [roundExt_finite {} hr, pack80_eq]
  simp [show roundedHalf mode s n ≠ 0 by omega, hL, hq, mk80,
    show ((E : Int) - 16382 + 16383).toNat = E + 1 by omega]

theorem normal (a : X87Extended80) (hl : 1 ≤ a.exponent) (hu : a.exponent ≤ 32766)
    (hj : 2 ^ 63 ≤ a.significand.toNat) : a.classify = .normal := by
  rw [X87Extended80.classify_exp_mid a (by omega) (by omega), X87Extended80.integerBit_eq]
  simp only [hj, decide_true, ↓reduceIte]

theorem addVals_eq {a b : X87Extended80} (h : Operands a b) (mode : RC) :
    addVals 64 mode a.toBits b.toBits false = (sum a b mode).toPacked := by
  obtain ⟨hl, hu⟩ := bounds h
  obtain ⟨he, he', hb, hs, hma, hmb⟩ := h
  have ha := normal a he (by omega) hma
  have hb' := normal b (by omega) (by omega) hmb
  have de (v : X87Extended80) (hv : v.classify = .normal) : isDenormal80 v.toBits = false := by
    simp [← Bool.not_eq_true, isDenormal80_toBits, hv]
  simp only [addVals, classify_toBits, ha, hb', hb, hs, max_eq_left he]
  simp [show a.significand.toNat ≠ 0 by omega, show b.significand.toNat ≠ 0 by omega,
    deOf, de a ha, de b hb', sum, Extended80.Result.toPacked, round_sum mode a.sign hl hu he he']

theorem sum_flags {a b : X87Extended80} (h : Operands a b) (mode : RC) :
    let n := a.significand.toNat + b.significand.toNat
    let r := sum a b mode
    (r.exc.pe = true ↔ r.value.significand.toNat * 2 ≠ n) ∧
    (r.c1 = true ↔ r.value.significand.toNat * 2 > n) := by
  have hu := (half_bounds mode a.sign (bounds h).1 (bounds h).2).2
  simp only [sum, X87Extended80.significand_pack, Nat.mod_eq_of_lt hu, beq_iff_eq]
  obtain ⟨hpe, hc⟩ := half_flags mode a.sign (a.significand.toNat + b.significand.toNat)
  exact ⟨hpe.symm, hc⟩

theorem sum_tag {a b : X87Extended80} (h : Operands a b) (mode : RC) :
    tagOf (sum a b mode).value.toBits = 0 := by
  obtain ⟨hl, hu⟩ := half_bounds mode a.sign (bounds h).1 (bounds h).2
  have he := h.2.1
  have hn : (sum a b mode).value.classify = .normal := by
    apply normal <;> simp only [sum, X87Extended80.exponent_pack, X87Extended80.significand_pack]
    all_goals omega
  simp [tagOf, classify_toBits, hn, isDenormal80_toBits]

end Silmaril.Proofs.Machine.ArchFragment.X86.Fadd
