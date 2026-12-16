module

public import Silmaril.SSA.UnconditionalConsequence.Defs

/-! # Uniform multipliers compose and survive feedback -/

public section

namespace Silmaril.Proofs.SSA.UnconditionalConsequence

open Silmaril.SSA.UnconditionalConsequence Cost

universe u
variable {D E A B C : Type u}

theorem trans {f g h : Cost D A} (fg : Covers f g) (gh : Covers g h) : Covers f h := by
  obtain ⟨k, e⟩ := fg
  obtain ⟨l, p⟩ := gh
  refine ⟨l * k, fun d a n r => ?_⟩
  obtain ⟨m, s, t⟩ := e _ _ _ r
  obtain ⟨i, u, v⟩ := p _ _ _ s
  exact ⟨i, u, by rw [Nat.mul_assoc]; exact v.trans (Nat.mul_le_mul_left _ t)⟩

theorem bind_covers {f f' : Cost D A} {g g' : Cost (D × A) B}
    (hf : Covers f f') (hg : Covers g g') : Covers (Cost.bind f g) (Cost.bind f' g') := by
  obtain ⟨k, e⟩ := hf
  obtain ⟨l, p⟩ := hg
  refine ⟨k + l, ?_⟩
  rintro d b n ⟨a, i, j, r, s, rfl⟩
  obtain ⟨i', r', t⟩ := e _ _ _ r
  obtain ⟨j', s', u⟩ := p _ _ _ s
  refine ⟨i' + j', ⟨a, i', j', r', s', rfl⟩, ?_⟩
  simp only [Nat.add_mul, Nat.mul_add] at *
  omega

theorem case_covers {f f' : Cost (D × A) C} {g g' : Cost (D × B) C}
    (hf : Covers f f') (hg : Covers g g') : Covers (Cost.case f g) (Cost.case f' g') := by
  obtain ⟨k, e⟩ := hf
  obtain ⟨l, p⟩ := hg
  refine ⟨k + l, ?_⟩
  rintro ⟨d, a | b⟩ c n t
  · obtain ⟨m, s, h⟩ := e _ _ _ t
    exact ⟨m, s, h.trans (Nat.mul_le_mul_right _ (by omega))⟩
  · obtain ⟨m, s, h⟩ := p _ _ _ t
    exact ⟨m, s, h.trans (Nat.mul_le_mul_right _ (by omega))⟩

/-- The extra unit per back edge pays for the additive constant at each step. -/
theorem accumulate {i j i' j' k : ℕ} (h : i' + 1 ≤ k * (i + 1)) (t : j' + 1 ≤ k * (j + 1)) :
    i' + 1 + j' + 1 ≤ k * (i + 1 + j + 1) := by
  simp only [Nat.mul_add] at *
  omega

theorem iter_covers {f g : Cost (D × A) (B ⊕ A)} (h : Covers f g) : Covers (iter f) (iter g) := by
  obtain ⟨k, p⟩ := h
  refine ⟨k, ?_⟩
  rintro ⟨d, a⟩ b n r
  change Run f d a b n at r
  induction r with
  | done e =>
    obtain ⟨i, s, t⟩ := p _ _ _ e
    exact ⟨i, .done s, t⟩
  | step e _ ih =>
    obtain ⟨i, s, t⟩ := p _ _ _ e
    obtain ⟨j, v, u⟩ := ih
    exact ⟨_, .step s v, accumulate t u⟩

end Silmaril.Proofs.SSA.UnconditionalConsequence
