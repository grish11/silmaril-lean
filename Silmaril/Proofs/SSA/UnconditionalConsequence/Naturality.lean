module

public import Silmaril.SSA.UnconditionalConsequence.Defs

/-! # Moving a continuation to each exit preserves costs -/

public section

namespace Silmaril.Proofs.SSA.UnconditionalConsequence

open Silmaril.SSA.UnconditionalConsequence Cost

universe u
variable {D E A B C : Type u}

variable {g : Cost (D × A) (B ⊕ A)} {h : Cost (D × B) C}
  {d : D} {a : A} {b : B} {c : C} {i j : ℕ}

private abbrev post (g : Cost (D × A) (B ⊕ A)) (h : Cost (D × B) C) : Cost (D × A) (C ⊕ A) :=
  Cost.bind g (Cost.case (Cost.bind (reidx (fun p => (p.1.1, p.2)) h) (Cost.pure fun p => Sum.inl p.2))
    (Cost.pure fun p => Sum.inr p.2))

private theorem append (r : Run g d a b i) (s : h (d,b) c j) :
    Run (post g h) d a c (i + j) := by
  induction r with
  | done t => exact .done ⟨.inl _, _, j, t, ⟨c, j, 0, s, ⟨rfl,rfl⟩, rfl⟩, rfl⟩
  | step t _ ih =>
    rw [Nat.add_assoc]
    exact .step ⟨.inr _, _, 0, t, ⟨rfl,rfl⟩, rfl⟩ (ih s)

private theorem split (r : Run (post g h) d a c i) :
    ∃ b n m, Run g d a b n ∧ h (d,b) c m ∧ i = n + m := by
  induction r with
  | done t =>
    obtain ⟨(b | a'), n, m, e, s, rfl⟩ := t
    · obtain ⟨x, k, _, p, ⟨q, rfl⟩, rfl⟩ := s
      cases q
      exact ⟨b, n, _, .done e, p, rfl⟩
    · cases s.1
  | step t _ ih =>
    obtain ⟨(b | a'), n, m, e, s, rfl⟩ := t
    · obtain ⟨_, _, _, _, ⟨q, _⟩, _⟩ := s
      cases q
    · obtain ⟨q, rfl⟩ := s
      cases q
      obtain ⟨b, k, l, p, v, rfl⟩ := ih
      exact ⟨b, _, l, .step e p, v, by omega⟩

theorem iter_bind (g : Cost (D × A) (B ⊕ A)) (h : Cost (D × B) C) :
    Cost.bind (iter g) (reidx (fun p => (p.1.1, p.2)) h) =
      iter (Cost.bind g (Cost.case
        (Cost.bind (reidx (fun p => (p.1.1, p.2)) h) (Cost.pure fun p => Sum.inl p.2))
        (Cost.pure fun p => Sum.inr p.2))) := by
  funext ⟨d,a⟩ c n
  apply propext
  refine ⟨?_, split⟩
  rintro ⟨b, i, j, t, s, rfl⟩
  exact append t s

end Silmaril.Proofs.SSA.UnconditionalConsequence
