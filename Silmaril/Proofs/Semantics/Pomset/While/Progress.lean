module

public import Silmaril.Semantics.Pomset.While.Defs
public import Silmaril.Semantics.Pomset.Thms
import Mathlib.Data.Fintype.EquivFin

/-! # Occurrence progress in an infinite unrolling -/

public section

namespace Silmaril.Semantics.Pomset.While.Proofs

universe u v

variable {L : Type v} {g : Bool → Language.{u} L} {C : Language.{u} L} {P : Pomset.{u} L}

/-- Even if a block is infinite and suppresses later blocks, the retained
carrier is infinite. Adapted from the SPARC unbuffering argument. -/
theorem omegaSeq_infinite {Q : ℕ → Pomset.{u} L} (hne : ∀ n, Nonempty (Q n).E) :
    ¬ Finite (omegaSeq Q).E := by
  intro hf
  have hall (n : ℕ) : Finite (Q n).E := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      let f : (Q n).E → (omegaSeq Q).E := fun a => ⟨⟨n, a⟩, ih⟩
      apply Finite.of_injective f
      intro a b h
      exact eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2
  let f : ℕ → (omegaSeq Q).E := fun n => ⟨⟨n, (hne n).some⟩, fun m _ => hall m⟩
  have hi : Function.Injective f := fun _ _ h => congrArg (fun a : (omegaSeq Q).E => a.1.1) h
  exact @not_finite ℕ _ (Finite.of_injective f hi)

/-- A true test contributes at least one occurrence. No finiteness or progress
assumption on the body is needed. -/
theorem unrollOmega_infinite (hg : ∀ B ∈ g true, Nonempty B.E) (h : P ∈ unrollOmega g C) :
    ¬ Finite P.E := by
  obtain ⟨B, K, hb, _, rfl⟩ := h
  apply omegaSeq_infinite
  intro n
  obtain ⟨a⟩ := hg _ (hb n)
  exact ⟨⟨.inl a, .inl rfl⟩⟩

end Silmaril.Semantics.Pomset.While.Proofs
