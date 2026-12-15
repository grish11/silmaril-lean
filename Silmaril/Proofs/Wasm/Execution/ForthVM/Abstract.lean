module

public import Silmaril.Wasm.Execution.ForthVM.Defs
public import Mathlib.Logic.Relation
import Silmaril.Calculi.Forth.Thms

/-! Compare the two-cell interpreter with paths of the unbounded Forth machine. -/

public section
namespace Silmaril.Wasm.Execution.ForthVM.Proofs

open Silmaril.Calculi

private abbrev Overflows (q : State) :=
  ∃ t, Relation.ReflTransGen (fun a b => machine.step a = .more b) q t ∧ 2 < t.stack.length

private theorem fits_no_overflow {q : State} (h : Fits q) : ¬ Overflows q := by
  rintro ⟨t, steps, large⟩
  have small : Fits t := by
    clear large
    induction steps with
    | refl => exact h
    | tail _ step ih =>
      cases ih with
      | halt _ endStep => rw [endStep] at step; contradiction
      | more _ nextStep fits => cases nextStep.symm.trans step; exact fits
  cases small <;> omega

private theorem more_tail {i : Forth.Word Cell Empty Prim} {is : Code} {xs : List Cell}
    {t : State} (h : machine.step ⟨i :: is, xs, []⟩ = .more t) :
    t = ⟨is, t.stack, []⟩ := by
  cases i with
  | call n | branch n _ => exact n.elim
  | lit _ => cases h; rfl
  | prim p =>
    simp only [Forth.Machine.step] at h
    cases hp : machine.applyPrim p xs <;> rw [hp] at h <;> cases h
    rfl

private theorem bounded_cases (is : Code) (xs : List Cell) :
    (∃ r, bounded is xs = some r ∧ Fits ⟨is, xs, []⟩ ∧ Forth.Eval machine ⟨is, xs, []⟩ r) ∨
    (bounded is xs = none ∧ Overflows ⟨is, xs, []⟩) := by
  induction is generalizing xs with
  | nil =>
    by_cases h : xs.length ≤ 2
    · exact .inl ⟨.ok xs, by simp [bounded, h], .halt h rfl, .halt rfl⟩
    · exact .inr ⟨by simp [bounded, h], _, .refl, Nat.lt_of_not_ge h⟩
  | cons i is ih =>
    by_cases h : xs.length ≤ 2
    · cases step : machine.step ⟨i :: is, xs, []⟩ with
      | halt r => exact .inl ⟨r, by simp [bounded, h, step], .halt h step, .halt step⟩
      | more t =>
        rw [more_tail step] at step
        rcases ih t.stack with ⟨r, eq, fits, ev⟩ | ⟨eq, u, path, large⟩
        · exact .inl ⟨r, by simp [bounded, h, step, eq], .more h step fits, .more step ev⟩
        · exact .inr ⟨by simp [bounded, h, step, eq], u, path.head step, large⟩
    · exact .inr ⟨by simp [bounded, h], _, .refl, Nat.lt_of_not_ge h⟩

theorem bounded_some_iff {is : Code} {xs : List Cell} {r : Forth.Outcome Cell} :
    bounded is xs = some r ↔ Fits ⟨is, xs, []⟩ ∧ Forth.Eval machine ⟨is, xs, []⟩ r := by
  rcases bounded_cases is xs with ⟨v, eq, fits, ev⟩ | ⟨eq, over⟩
  · rw [eq, Option.some.injEq]
    exact ⟨fun h => ⟨fits, h ▸ ev⟩, fun h => ev.deterministic h.2⟩
  · simp [eq, show ¬ Fits ⟨is, xs, []⟩ from fun h => fits_no_overflow h over]

theorem bounded_none_iff {is : Code} {xs : List Cell} :
    bounded is xs = none ↔ ¬ Fits ⟨is, xs, []⟩ := by
  rcases bounded_cases is xs with ⟨r, eq, fits, _⟩ | ⟨eq, over⟩
  · simp [eq, fits]
  · exact ⟨fun _ h => fits_no_overflow h over, fun _ => eq⟩

theorem bounded_none_iff_overflow {is : Code} {xs : List Cell} :
    bounded is xs = none ↔ ∃ t, Relation.ReflTransGen (fun a b => machine.step a = .more b)
      ⟨is, xs, []⟩ t ∧ 2 < t.stack.length := by
  rcases bounded_cases is xs with ⟨r, eq, fits, _⟩ | ⟨eq, over⟩
  · exact ⟨fun h => by rw [eq] at h; contradiction, fun h => (fits_no_overflow fits h).elim⟩
  · exact ⟨fun _ => over, fun _ => eq⟩

private theorem applyPrim_ne_invalidOperand (p : Prim) (xs : List Cell) :
    applyPrim p xs ≠ .error .invalidOperand := by
  rcases xs with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> cases p <;> simp [applyPrim, Forth.StackOp.apply]

theorem eval_ne_invalidOperand {q : State} {r : Forth.Outcome Cell}
    (ev : Forth.Eval machine q r) : r ≠ .error .invalidOperand := by
  induction ev with
  | more _ _ ih => exact ih
  | @halt q r h =>
    rcases q with ⟨_ | ⟨i, is⟩, xs, ks⟩
    · cases ks <;> cases h
      simp
    · cases i with
      | call n | branch n _ => exact n.elim
      | lit _ => cases h
      | prim p =>
        simp only [Forth.Machine.step, machine] at h
        cases hp : applyPrim p xs <;> rw [hp] at h <;> cases h
        exact hp ▸ applyPrim_ne_invalidOperand p xs

private theorem wide_inj (x y : Cell) : x.setWidth 64 = y.setWidth 64 ↔ x = y := by
  refine ⟨fun h => ?_, congrArg _⟩
  simpa using congrArg (BitVec.setWidth 32) h

private theorem wide_ne_large (x : Cell) {e : Answer} (he : 2^32 ≤ e.toNat) :
    x.setWidth 64 ≠ e := by
  intro eq
  rw [← eq, BitVec.toNat_setWidth_of_le (by decide)] at he
  exact Nat.not_le_of_lt x.isLt he

private theorem encode_iff (r : Option (Forth.Outcome Cell)) (h : r ≠ some (.error .invalidOperand)) :
    (∀ x : Cell, encode r = x.setWidth 64 ↔ r = some (.ok [x])) ∧
    (encode r = -1 ↔ r = some (.error .unknown)) ∧
    (encode r = -2 ↔ r = some (.error .underflow)) ∧
    (encode r = -3 ↔ r = none) ∧
    (encode r = -4 ↔ ∃ xs, r = some (.ok xs) ∧ xs.length ≠ 1) := by
  rcases r with _ | (e | (_ | ⟨x, _ | ⟨y, ys⟩⟩))
  · simp (disch := decide) [encode, wide_ne_large, eq_comm]
  · cases e <;> simp (disch := decide) [encode, wide_ne_large, eq_comm] at h ⊢
  · simp (disch := decide) [encode, wide_ne_large, eq_comm]
  · simp (disch := decide) [encode, wide_ne_large, wide_inj]
  · simp (disch := decide) [encode, wide_ne_large, eq_comm]

theorem spec_iff (code input : Cell) :
    let q : State := ⟨unpack 8 code, [input], []⟩
    (∀ x : Cell, spec code input = x.setWidth 64 ↔ Fits q ∧ Forth.Eval machine q (.ok [x])) ∧
    (spec code input = -1 ↔ Fits q ∧ Forth.Eval machine q (.error .unknown)) ∧
    (spec code input = -2 ↔ Fits q ∧ Forth.Eval machine q (.error .underflow)) ∧
    (spec code input = -3 ↔ ∃ t, Relation.ReflTransGen (fun a b => machine.step a = .more b)
      q t ∧ 2 < t.stack.length) ∧
    (spec code input = -4 ↔ Fits q ∧ ∃ xs, Forth.Eval machine q (.ok xs) ∧ xs.length ≠ 1) := by
  have h : bounded (unpack 8 code) [input] ≠ some (.error .invalidOperand) :=
    fun e => eval_ne_invalidOperand (bounded_some_iff.mp e).2 rfl
  simpa only [spec, bounded_some_iff, bounded_none_iff_overflow, and_assoc, exists_and_left]
    using encode_iff _ h

end Silmaril.Wasm.Execution.ForthVM.Proofs
