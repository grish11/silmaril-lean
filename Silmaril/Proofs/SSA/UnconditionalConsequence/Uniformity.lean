module

public import Silmaril.SSA.UnconditionalConsequence.Quotient
import Silmaril.Proofs.SSA.UnconditionalConsequence.Comparison

/-! # Simulations project and lift finite runs with one uniform multiplier -/

public section

namespace Silmaril.Proofs.SSA.UnconditionalConsequence

open Silmaril.SSA.UnconditionalConsequence Cost

universe u
variable {D E A B C : Type u}

variable {X : Type u} (h : D × A → X) (g : Cost (D × A) (B ⊕ A))
  (f : Cost (D × X) (B ⊕ X))

private abbrev image : Cost (D × A) (B ⊕ X) :=
  Cost.bind g (Cost.case (Cost.pure fun p => Sum.inl p.2)
    (Cost.pure fun p => Sum.inr (h (p.1.1, p.2))))

private abbrev along : D × A → D × X := fun p => (p.1, h p)

private theorem project (hyp : Covers (image h g) (reidx (along h) f)) :
    Covers (iter g) (reidx (along h) (iter f)) := by
  obtain ⟨k, sim⟩ := hyp
  refine ⟨k, ?_⟩
  rintro ⟨d,a⟩ b n r
  change Run g d a b n at r
  change ∃ m, Run f d (h (d,a)) b m ∧ m + 1 ≤ k * (n + 1)
  induction r with
  | done e =>
    obtain ⟨i, s, t⟩ := sim _ (.inl _) _ ⟨.inl _, _, 0, e, ⟨rfl,rfl⟩, rfl⟩
    exact ⟨i, .done s, t⟩
  | step e _ ih =>
    obtain ⟨i, s, t⟩ := sim _ (.inr _) _ ⟨.inr _, _, 0, e, ⟨rfl,rfl⟩, rfl⟩
    obtain ⟨j, v, u⟩ := ih
    exact ⟨_, .step s v, accumulate t u⟩

private theorem lift (hyp : Covers (reidx (along h) f) (image h g)) :
    Covers (reidx (along h) (iter f)) (iter g) := by
  obtain ⟨k, sim⟩ := hyp
  refine ⟨k, ?_⟩
  rintro ⟨d,a⟩ b n r
  change Run f d (h (d,a)) b n at r
  change ∃ m, Run g d a b m ∧ m + 1 ≤ k * (n + 1)
  generalize eq : h (d,a) = x at r
  induction r generalizing a with
  | done e =>
    subst_vars
    obtain ⟨_, ⟨(b | a'), i, _, s, ⟨q, rfl⟩, rfl⟩, t⟩ := sim (d,a) _ _ e <;> cases q
    exact ⟨_, .done s, t⟩
  | step e _ ih =>
    subst_vars
    obtain ⟨_, ⟨(b | a'), i, _, s, ⟨q, rfl⟩, rfl⟩, t⟩ := sim (d,a) _ _ e
    · cases q
    · obtain ⟨j, v, u⟩ := ih a' (Sum.inr.inj q).symm
      exact ⟨_, .step s v, accumulate t u⟩

theorem iter_unif (hyp : Hom.mk (Cost.bind g (Cost.case (Cost.pure fun p => Sum.inl p.2)
      (Cost.pure fun p => Sum.inr (h (p.1.1, p.2))))) =
    Hom.mk (reidx (fun p => (p.1,h p)) f)) :
    Hom.mk (iter g) = Hom.mk (reidx (fun p => (p.1,h p)) (iter f)) :=
  Hom.mk_eq.mpr ⟨project h g f (Hom.mk_eq.mp hyp).1, lift h g f (Hom.mk_eq.mp hyp).2⟩

end Silmaril.Proofs.SSA.UnconditionalConsequence
