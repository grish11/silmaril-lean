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

theorem half_bounds {n : Nat} (hl : 2 ^ 64 ≤ n) (hu : n ≤ 2 ^ 65 - 2) :
    2 ^ 63 ≤ halfEven n ∧ halfEven n < 2 ^ 64 := by
  unfold halfEven
  split <;> omega

private theorem round_one (s : Bool) (n : Nat) (e : Int) :
    roundAt .nearest s n e false (e + 1) =
      ⟨halfEven n, e + 1, n % 2 == 1, n % 4 == 3⟩ := by
  have hi : (n % 2 != 0) = (n % 2 == 1) := by
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne, beq_iff_eq]
    omega
  have hu : (decide (n % 2 > 1) || (n % 2 == 1 && n / 2 % 2 == 1)) = (n % 4 == 3) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    omega
  simp [roundAt, Nat.shiftRight_eq_div_pow, hi, hu, halfEven]

private theorem round_sum (s : Bool) {n E : Nat} (hl : 2 ^ 64 ≤ n) (hu : n ≤ 2 ^ 65 - 2)
    (he : 1 ≤ E) (he' : E ≤ 32765) :
    roundExt 64 .nearest s n ((E : Int) - 16446) false {} =
      ⟨(X87Extended80.pack s (E + 1) (halfEven n)).toBits,
        { pe := n % 2 == 1 }, n % 4 == 3, false⟩ := by
  obtain ⟨hql, hqu⟩ := half_bounds hl hu
  have hn : bitlen n = 65 := by
    rw [bitlen, ite_eq_right (by omega), (Nat.log2_eq_iff (k := 64) (by omega)).mpr ⟨hl, by omega⟩]
  have hq : bitlen (halfEven n) = 64 := by
    rw [bitlen, ite_eq_right (by omega), (Nat.log2_eq_iff (k := 63) (by omega)).mpr ⟨hql, hqu⟩]
  let e := (E : Int) - 16446
  have hk : lead n e - (64 : Nat) + 1 = e + 1 := by simp [lead, hn]; omega
  have hmin : (Fmt.ext 64).kmin ≤ e + 1 := by unfold Fmt.kmin Fmt.ext; dsimp; omega
  have hL : lead (halfEven n) (e + 1) = (E : Int) - 16382 := by simp [lead, hq, e]; omega
  have hr : round (Fmt.ext 64) .nearest s n e false =
      .finite ⟨halfEven n, e + 1, n % 2 == 1, n % 4 == 3⟩ false := by
    simp only [Silmaril.X86.Features.Fpu.round, show (Fmt.ext 64).p = 64 from rfl, hk,
      max_eq_left hmin, round_one, hL]
    simp [Fmt.ext, show ¬ (E : Int) - 16382 < -16382 by omega,
      show ¬ (E : Int) - 16382 > 16383 by omega]
  rw [roundExt_finite {} hr, pack80_eq]
  simp [show halfEven n ≠ 0 by omega, hL, hq, mk80,
    show ((E : Int) - 16382 + 16383).toNat = E + 1 by omega]

theorem normal (a : X87Extended80) (hl : 1 ≤ a.exponent) (hu : a.exponent ≤ 32766)
    (hj : 2 ^ 63 ≤ a.significand.toNat) : a.classify = .normal := by
  rw [X87Extended80.classify_exp_mid a (by omega) (by omega), X87Extended80.integerBit_eq]
  simp only [hj, decide_true, ↓reduceIte]

theorem addVals_eq {a b : X87Extended80} (h : Operands a b) :
    addVals 64 .nearest a.toBits b.toBits false = (sum a b).toPacked := by
  obtain ⟨hl, hu⟩ := bounds h
  obtain ⟨he, he', hb, hs, hma, hmb⟩ := h
  have ha := normal a he (by omega) hma
  have hb' := normal b (by omega) (by omega) hmb
  have de (v : X87Extended80) (hv : v.classify = .normal) : isDenormal80 v.toBits = false := by
    simp [← Bool.not_eq_true, isDenormal80_toBits, hv]
  simp only [addVals, classify_toBits, ha, hb', hb, hs, max_eq_left he]
  simp [show a.significand.toNat ≠ 0 by omega, show b.significand.toNat ≠ 0 by omega,
    deOf, de a ha, de b hb', sum, Extended80.Result.toPacked, round_sum a.sign hl hu he he']

theorem sum_tag {a b : X87Extended80} (h : Operands a b) :
    tagOf (sum a b).value.toBits = 0 := by
  obtain ⟨hl, hu⟩ := half_bounds (bounds h).1 (bounds h).2
  have he := h.2.1
  have hn : (sum a b).value.classify = .normal := by
    apply normal <;> simp only [sum, X87Extended80.exponent_pack, X87Extended80.significand_pack]
    all_goals omega
  simp [tagOf, classify_toBits, hn, isDenormal80_toBits]

end Silmaril.Proofs.Machine.ArchFragment.X86.Fadd
