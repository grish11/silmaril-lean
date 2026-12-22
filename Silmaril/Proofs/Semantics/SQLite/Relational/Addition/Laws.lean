module

public import Silmaril.Semantics.SQLite.Relational.Addition.Defs

public section

namespace Silmaril.SQLite.Relational.Addition.Proofs

open Silmaril.SQLite.Relational.Substitution

/-- The INTEGER branch returns `a + b` (Substitution/Defs.lean lines 322–327).
Only the bounds on the sum are needed for its readback. See `Int64.toInt_add`
in Init/Data/SInt/Lemmas.lean lines 2017–2018 and `Int.bmod_eq_of_le` in
Init/Data/Int/DivMod/Lemmas.lean lines 2914–2916. -/
theorem sqlArith_add_exact_proof (a b : Int64)
    (_aLo : 0 ≤ a.toInt) (_aHi : a.toInt ≤ 9223372036854775807)
    (_bLo : 0 ≤ b.toInt) (_bHi : b.toInt ≤ 9223372036854775807)
    (lo : 0 ≤ a.toInt + b.toInt) (hi : a.toInt + b.toInt ≤ 9223372036854775807) :
    ∃ n : Int64, n.toInt = a.toInt + b.toInt ∧
      sqlArith .add (.integer a) (.integer b) = .ok (.integer n) := by
  refine ⟨a + b, ?_, rfl⟩
  rw [Int64.toInt_add]
  apply Int.bmod_eq_of_le
  · exact Int.le_trans (by decide) lo
  · exact Int.lt_of_le_of_lt hi (by decide)

private theorem bounds {e : ClosedExpr} {z : Int} (h : BoundedSum e z) :
    0 ≤ z ∧ z ≤ 9223372036854775807 := by
  cases h with
  | lit _ lo hi => exact ⟨lo, hi⟩
  | add _ _ lo hi => exact ⟨lo, hi⟩

/-- Choose each subtree's INTEGER before considering the row. The arithmetic
branch evaluates both children in that row and calls `sqlArith` on their values
(Substitution/Defs.lean lines 345–347 and 373–381). -/
theorem eval_exact_proof : Task.evalExact := by
  intro e z h
  induction h with
  | lit n _ _ => exact ⟨n, rfl, fun _ => rfl⟩
  | add left right lo hi ihLeft ihRight =>
    obtain ⟨a, rfl, ha⟩ := ihLeft
    obtain ⟨b, rfl, hb⟩ := ihRight
    obtain ⟨aLo, aHi⟩ := bounds left
    obtain ⟨bLo, bHi⟩ := bounds right
    obtain ⟨n, hn, ok⟩ := sqlArith_add_exact_proof a b aLo aHi bLo bHi lo hi
    refine ⟨n, hn, fun row => ?_⟩
    unfold ClosedExpr.eval at ha hb ⊢
    rw [Expr.evalWith, ha row, hb row]
    exact ok

/-- Use the empty input row of `selectOne` (Addition/Defs.lean lines 31–37).
The INTEGER and its exact value come from `eval_exact_proof` (lines 36–49). -/
theorem select_exact_proof : Task.selectExact := by
  intro e z h
  obtain ⟨n, hn, ok⟩ := eval_exact_proof e z h
  refine ⟨n, hn, ?_⟩
  unfold selectOne
  rw [ok (fun _ => none)]
  rfl

end Silmaril.SQLite.Relational.Addition.Proofs
