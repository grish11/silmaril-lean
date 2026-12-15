module

public import Silmaril.Wasm.Execution.VecAdd.Defs
import Silmaril.Numeric.Ieee754.Std.CoreBridge
import Silmaril.Numeric.Ieee754.Thms

/-! CoreBridge compares rational values. Recover the sign separately, including exact zero. -/

namespace Silmaril.Proofs.Wasm.VecAdd

open Silmaril.Wasm.VecAdd Silmaril.Numeric.Ieee754
open Conformance Std.CoreBridge Float.Model Float.Model.UnpackedFloat

private abbrev rn := RoundingMode.nearestTiesToEven

private def negative : UnpackedFloat → Bool
  | .zero s | .finite s .. | .infinity s => decide (s = .negative)
  | .notANumber => false

private theorem negative_unpack (f : Format) (b : BitVec f.numBits)
    (h : UnpackedFloat.unpack f b ≠ .notANumber) :
    negative (UnpackedFloat.unpack f b) =
      b.toNat.testBit (f.exponentBits + f.mantissaBitsWithoutImplicit) := by
  have hs : decide (Sign.ofBitVec (unpackSign b) = .negative) =
      ((unpackSign b).toNat == 1) := by
    generalize unpackSign b = s
    exact (by decide : ∀ s : BitVec 1, decide (Sign.ofBitVec s = .negative) = (s.toNat == 1)) s
  rw [unpackSign_toNat] at hs
  have ht : (field b.toNat (f.exponentBits + f.mantissaBitsWithoutImplicit) 1 == 1) =
      b.toNat.testBit (f.exponentBits + f.mantissaBitsWithoutImplicit) := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Bool.eq_iff_iff]
    simp [field]
  unfold UnpackedFloat.unpack at *
  dsimp only at *
  split_ifs at * <;> first | exact hs.trans ht | contradiction

-- Core's model construction repacks the input to canonicalize NaNs.
private theorem negative_model (f : Format) (b : BitVec f.numBits) {a : ℚ}
    (h : value? (UnpackedFloat.unpack f ((UnpackedFloat.unpack f b).pack f)) = some a) :
    negative (UnpackedFloat.unpack f ((UnpackedFloat.unpack f b).pack f)) =
      b.toNat.testBit (f.exponentBits + f.mantissaBitsWithoutImplicit) := by
  rw [value?_unpack_pack_unpack] at h
  rw [pack_unpack]
  split
  next he => rw [value?_unpack_of_maxExponent f b he.1] at h; contradiction
  next => exact negative_unpack f b (by intro hn; rw [hn] at h; contradiction)

private theorem negative_round (f : Format) (u : UnpackedFloat) :
    negative (Rounding.roundUnpacked f rn u) = negative u := by
  cases u <;> try rfl
  simp only [Rounding.roundUnpacked, Rounding.roundWithAccuracy]
  split <;> rfl

private theorem negative_of_nonzero {u : UnpackedFloat} {a : ℚ}
    (h : value? u = some a) (ha : a ≠ 0) : negative u = decide (a < 0) := by
  cases u with
  | notANumber | infinity _ => contradiction
  | zero _ => simp at h; exact (ha h.symm).elim
  | finite s m e hm =>
    have hp : 0 < (m : ℚ) * 2 ^ e := by positivity
    simp only [value?_finite, Option.some.injEq] at h
    subst a
    cases s <;> simp [negative, Sign.apply, dyadic, hp, not_lt_of_ge hp.le]

-- Exact cancellation gives +0. Two negative zero operands give −0.
private theorem negative_add {x y : UnpackedFloat} {a b : ℚ}
    (hx : value? x = some a) (hy : value? y = some b) :
    negative (Rounding.addExact rn x y) =
      if a + b = 0 then Std.sumZeroSign rn (negative x) (negative y)
      else decide (a + b < 0) := by
  split
  next hz =>
    cases x <;> cases y <;> try contradiction
    case zero.zero s t => cases s <;> cases t <;> rfl
    case zero.finite s t m e hm | finite.zero t m e hm s =>
      simp only [value?, Option.some.injEq] at hx hy
      subst a; subst b
      cases t <;> simp [Sign.apply] at hz <;> omega
    case finite.finite s m e hm t n d hn =>
      simp only [value?, Option.some.injEq] at hx hy
      subst a; subst b
      rw [addExact_finite_cancel rn s t m n e d hm hn hz]
      have hp : 0 < (m : ℚ) * 2 ^ e := by positivity
      have hq : 0 < (n : ℚ) * 2 ^ d := by positivity
      cases s <;> cases t <;> first | rfl | simp [dyadic, Sign.apply] at hz; linarith
  next hn => exact negative_of_nonzero (value?_addExact rn hx hy) hn

private abbrev model (f : Format) (x : BitVec f.numBits) :=
  UnpackedFloat.unpack f ((UnpackedFloat.unpack f x).pack f)

private abbrev signBit (f : Format) (x : BitVec f.numBits) :=
  x.toNat.testBit (f.exponentBits + f.mantissaBitsWithoutImplicit)

private theorem core_sign (f : Format) (x y : BitVec f.numBits) {a b : ℚ}
    (hx : value? (model f x) = some a) (hy : value? (model f y) = some b)
    (hr : NoExponentOverflow f (Rounding.roundUnpacked f rn
      (Rounding.addExact rn (model f x) (model f y)))) :
    signBit f (Rounding.addRounded f rn (model f x) (model f y)) =
      if a + b = 0 then Std.sumZeroSign rn (signBit f x) (signBit f y)
      else decide (a + b < 0) := by
  obtain ⟨_, hv, _⟩ := packRounded_rne_optimal_of_value f _ _ (value?_addExact rn hx hy) hr
  unfold signBit Rounding.addRounded
  rw [← negative_unpack f _ (by intro hn; rw [hn] at hv; contradiction),
    unpack_packRounded _ _ _ hr, negative_round, negative_add hx hy]
  simp only [model, negative_model f x hx, negative_model f y hy]

variable {F : Std.Interchange}

private theorem field_sign {x : Binary F} {s m} (h : x.datum = .fin s m) :
    x.fields.sign = s := by
  unfold Binary.datum Std.Interchange.decode at h
  split_ifs at h <;> cases h <;> rfl

-- Numeric rank determines the magnitude index. At rank zero we still need the sign.
private theorem word_eq {x y : Binary F} {q : ℚ}
    (hx : datumValue? x.datum = some q) (hy : datumValue? y.datum = some q)
    (hs : x.fields.sign = y.fields.sign) : x = y := by
  obtain ⟨_, _, dx, vx⟩ := fin_of_value hx
  obtain ⟨_, _, dy, vy⟩ := fin_of_value hy
  have hr : x.numericRank = y.numericRank := by
    apply le_antisymm <;> apply le_of_not_gt
    · rw [Binary.numericRank_lt_iff dy dx, vy, vx]; exact lt_irrefl _
    · rw [Binary.numericRank_lt_iff dx dy, vx, vy]; exact lt_irrefl _
  have hi : x.magnitudeIndex = y.magnitudeIndex := by
    unfold Binary.numericRank at hr
    rw [hs] at hr
    split at hr <;> omega
  rw [← Binary.ofMagnitudeIndex_index x, hs, hi, Binary.ofMagnitudeIndex_index]

-- The portable delivery preserves the sign specified by the exact sum.
private theorem delivered_sign {x y : Binary F} {a b : ℚ}
    (hx : datumValue? x.datum = some a) (hy : datumValue? y.datum = some b)
    {s m} (h : (x + y).datum = .fin s m) :
    s = if a + b = 0 then Std.sumZeroSign rn x.fields.sign y.fields.sign
        else decide (a + b < 0) := by
  obtain ⟨_, _, dx, vx⟩ := fin_of_value hx
  obtain ⟨_, _, dy, vy⟩ := fin_of_value hy
  have hd := Binary.deliver_spec (F := F) rn (Std.exactAdd rn x.datum y.datum)
  change Std.Deliver _ _ _ _ (x + y).datum _ at hd
  rw [h, dx, dy] at hd
  rw [field_sign dx, field_sign dy]
  simp only [Std.exactAdd, Std.nanOutcome, List.any, Std.Datum.isNaN, Bool.or_false,
    vx, vy, Std.ofSigned] at hd
  by_cases hz : a + b = 0 <;> simp only [hz, ↓reduceIte] at hd ⊢
  all_goals
    obtain ⟨_, _, _, _, he, _⟩ := hd
    split at he <;> exact congrArg Std.Datum.signBit he

private theorem sum_eq {x y z : Binary F} {a b q : ℚ}
    (hx : datumValue? x.datum = some a) (hy : datumValue? y.datum = some b)
    (hz : datumValue? z.datum = some q) (hr : datumValue? (x + y).datum = some q)
    (hs : z.fields.sign = if a + b = 0 then Std.sumZeroSign rn x.fields.sign y.fields.sign
          else decide (a + b < 0)) :
    x + y = z ∧ (Std.deliverQ F.fmt .afterRounding rn
      (Std.exactAdd rn x.datum y.datum)).1.isNaN = false := by
  obtain ⟨_, _, hd, _⟩ := fin_of_value hr
  refine ⟨word_eq hr hz ((field_sign hd).trans ((delivered_sign hx hy hd).trans hs.symm)), ?_⟩
  have he := (Std.deliverQ_spec F.fmt .afterRounding rn _).unique
    (Binary.deliver_spec (F := F) rn (Std.exactAdd rn x.datum y.datum))
  rw [he.1]
  change (x + y).datum.isNaN = false
  rw [hd]; rfl

public theorem scalar32 (x y : Binary32) (h : inRange .f32x4 x y) :
    x + y = Binary32.equivF32.symm (F32.add (Binary32.equivF32 x) (Binary32.equivF32 y)) ∧
    (Std.deliverQ Std.Interchange.binary32.fmt .afterRounding .nearestTiesToEven
      (Std.exactAdd .nearestTiesToEven x.datum y.datum)).1.isNaN = false := by
  obtain ⟨hx, hy, hr⟩ := h
  obtain ⟨a, hx⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨b, hy⟩ := Option.isSome_iff_exists.mp hy
  obtain ⟨q, hz, _⟩ := F32.add_optimal hx hy hr
  let u := Binary32.equivF32 x
  let v := Binary32.equivF32 y
  refine sum_eq (x := x) (y := y) (z := Binary32.equivF32.symm (F32.add u v))
    ((F32.toRat?_eq_std u).symm.trans hx) ((F32.toRat?_eq_std v).symm.trans hy)
    ((F32.toRat?_eq_std (F32.add u v)).symm.trans hz) ?_ ?_
  · have hd := Binary.deliver_spec (F := .binary32) rn (Std.exactAdd rn x.datum y.datum)
    exact (F32.add_deliver u v hx hy hr hd).trans hz
  · rw [← F32.addWith_rne]
    exact core_sign .binary32 x.bits y.bits
      ((value?_model_unpack32 u).trans hx) ((value?_model_unpack32 v).trans hy) hr

public theorem scalar64 (x y : Binary64) (h : inRange .f64x2 x y) :
    x + y = Binary64.equivF64.symm (F64.add (Binary64.equivF64 x) (Binary64.equivF64 y)) ∧
    (Std.deliverQ Std.Interchange.binary64.fmt .afterRounding .nearestTiesToEven
      (Std.exactAdd .nearestTiesToEven x.datum y.datum)).1.isNaN = false := by
  obtain ⟨hx, hy, hr⟩ := h
  obtain ⟨a, hx⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨b, hy⟩ := Option.isSome_iff_exists.mp hy
  obtain ⟨q, hz, _⟩ := F64.add_optimal hx hy hr
  let u := Binary64.equivF64 x
  let v := Binary64.equivF64 y
  refine sum_eq (x := x) (y := y) (z := Binary64.equivF64.symm (F64.add u v))
    ((F64.toRat?_eq_std u).symm.trans hx) ((F64.toRat?_eq_std v).symm.trans hy)
    ((F64.toRat?_eq_std (F64.add u v)).symm.trans hz) ?_ ?_
  · have hd := Binary.deliver_spec (F := .binary64) rn (Std.exactAdd rn x.datum y.datum)
    exact (F64.add_deliver u v hx hy hr hd).trans hz
  · rw [← F64.addWith_rne]
    exact core_sign .binary64 x.bits y.bits
      ((value?_model_unpack64 u).trans hx) ((value?_model_unpack64 v).trans hy) hr

end Silmaril.Proofs.Wasm.VecAdd
