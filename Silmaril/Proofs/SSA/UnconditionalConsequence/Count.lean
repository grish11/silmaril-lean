module

public import Silmaril.SSA.UnconditionalConsequence.Countdown

/-! # Exact return costs, including the test on the final visit -/

public section

namespace Silmaril.Proofs.SSA.UnconditionalConsequence

open Silmaril.SSA.UnconditionalConsequence Cost

universe u

open Countdown

variable (f : Cost (Input.{u} × Number.{u}) (PUnit.{u+1} ⊕ Number.{u})) (d : Input.{u})
  (fee : ℕ) (profile : ∀ a x i, f (d,a) x i ↔ x = step a ∧ i = fee)

include profile in
private theorem unique_cost {a b i} (h : Run f d a b i) :
    i + 1 = (a.down + 1) * (fee + 1) := by
  induction h with
  | @done a b i e =>
    obtain ⟨eq, hi⟩ := (profile _ _ _).mp e
    subst i
    rcases a with ⟨_ | n⟩
    · simp
    · cases eq
  | @step a a' b i j e s ih =>
    obtain ⟨eq, hi⟩ := (profile _ _ _).mp e
    subst i
    rcases a with ⟨_ | n⟩
    · cases eq
    · cases eq
      change j + 1 = (n + 1) * (fee + 1) at ih
      change fee + 1 + j + 1 = (n + 1 + 1) * (fee + 1)
      rw [Nat.succ_mul]
      omega

include profile in
private theorem exits (n : ℕ) : ∃ i, Run f d ⟨n⟩ .unit i := by
  induction n with
  | zero => exact ⟨fee, .done ((profile _ _ _).mpr ⟨rfl,rfl⟩)⟩
  | succ n ih =>
    obtain ⟨i, s⟩ := ih
    exact ⟨_, .step ((profile _ _ _).mpr ⟨rfl,rfl⟩) s⟩

include profile in
private theorem cost_iff (i : ℕ) :
    Run f d d.2 .unit i ↔ i + 1 = (d.2.down + 1) * (fee + 1) := by
  refine ⟨unique_cost f d fee profile, fun t => ?_⟩
  obtain ⟨j,p⟩ := exits f d fee profile d.2.down
  have hj : j + 1 = (d.2.down + 1) * (fee + 1) := unique_cost f d fee profile p
  exact (Nat.succ.inj (hj.trans t.symm)) ▸ p

theorem fast_iff (d : Input.{u}) (i : ℕ) : fastCost d .unit i ↔ i = d.2.down := by
  change Run fastBody d d.2 .unit i ↔ _
  rw [cost_iff fastBody d 0 (fun _ _ _ => Iff.rfl)]
  simp

private theorem slow_profile (d : Input.{u}) (a : Number.{u}) (x : PUnit.{u+1} ⊕ Number.{u}) (i : ℕ) :
    slowBody (d,a) x i ↔ x = step a ∧ i = d.2.down := by
  constructor
  · rintro ⟨⟨⟩, n, _, f, ⟨e,rfl⟩, rfl⟩
    exact ⟨e, (fast_iff d _).mp f⟩
  · rintro ⟨e,rfl⟩
    exact ⟨.unit, _, 0, (fast_iff d _).mpr rfl, ⟨e,rfl⟩, rfl⟩

theorem slow_iff (d : Input.{u}) (i : ℕ) :
    slowCost d .unit i ↔ i + 1 = (d.2.down + 1) * (d.2.down + 1) :=
  cost_iff slowBody d _ (slow_profile d) i

/-- Input k refutes k as a proposed uniform multiplier. -/
theorem no_bound : ¬ Covers fastCost.{u} slowCost := by
  rintro ⟨k,h⟩
  let p : Input.{u} := (.unit, ⟨k⟩)
  obtain ⟨m,s,t⟩ := h p .unit k ((fast_iff p k).mpr rfl)
  have e : m + 1 = (k + 1) * (k + 1) := (slow_iff p m).mp s
  rw [e, Nat.succ_mul] at t
  omega

theorem improves : Covers slowCost.{u} fastCost := by
  refine ⟨1, ?_⟩
  rintro d ⟨⟩ n h
  refine ⟨d.2.down, (fast_iff d _).mpr rfl, ?_⟩
  rw [Nat.one_mul, (slow_iff d n).mp h, Nat.succ_mul]
  omega

end Silmaril.Proofs.SSA.UnconditionalConsequence
