module

public import Silmaril.SSA.UnconditionalConsequence.Defs

/-! # Flattening nested loops preserves the exact cost of each run -/

public section

namespace Silmaril.Proofs.SSA.UnconditionalConsequence

open Silmaril.SSA.UnconditionalConsequence Cost

universe u
variable {D E A B C : Type u}

open _root_.SSA.TypeModel.Rel (codiag)

variable {g : Cost (D × A) ((B ⊕ A) ⊕ A)} {d : D} {a : A} {b : B} {n : ℕ}

private abbrev flat (g : Cost (D × A) ((B ⊕ A) ⊕ A)) :=
  Cost.bind g (Cost.pure fun p => codiag p.2)

private theorem edge {x} (e : g (d,a) x n) : flat g (d,a) (codiag x) n :=
  ⟨x, n, 0, e, ⟨rfl, rfl⟩, rfl⟩

private theorem segment {x} (r : Run g d a x n) :
    (∀ b, x = .inl b → Run (flat g) d a b n) ∧
    (∀ a' b m, x = .inr a' → Run (flat g) d a' b m → Run (flat g) d a b (n + 1 + m)) := by
  induction r with
  | done e =>
    constructor
    · rintro b rfl; exact .done (edge e)
    · rintro a' b m rfl s; exact .step (edge e) s
  | step e _ ih =>
    refine ⟨fun b h => .step (edge e) (ih.1 b h), fun a' b m h s => ?_⟩
    simpa only [Nat.add_assoc] using Run.step (edge e) (ih.2 a' b m h s)

private theorem flatten (r : Run (iter g) d a b n) : Run (flat g) d a b n := by
  induction r with
  | done e => exact (segment e).1 _ rfl
  | step e _ ih => exact (segment e).2 _ _ _ rfl ih

private theorem inside {a' i} (e : g (d,a) (.inr a') i) (r : Run (iter g) d a' b n) :
    Run (iter g) d a b (i + 1 + n) := by
  cases r with
  | done s => exact .done (Run.step e s)
  | step s t =>
    have q := Run.step (f := iter g) (Run.step e s) t
    simpa only [Nat.add_assoc] using q

private theorem nest (r : Run (flat g) d a b n) : Run (iter g) d a b n := by
  induction r with
  | done e =>
    obtain ⟨((x | x) | x), i, _, p, ⟨h, rfl⟩, rfl⟩ := e <;> cases h
    exact .done (Run.done p)
  | step e _ ih =>
    obtain ⟨((x | x) | x), i, _, p, ⟨h, rfl⟩, rfl⟩ := e <;> cases h
    · exact .step (Run.done p) ih
    · exact inside p ih

theorem iter_codiag (g : Cost (D × A) ((B ⊕ A) ⊕ A)) :
    iter (iter g) = iter (Cost.bind g (Cost.pure fun p => codiag p.2)) := by
  funext ⟨d,a⟩ b n
  exact propext ⟨flatten, nest⟩

end Silmaril.Proofs.SSA.UnconditionalConsequence
