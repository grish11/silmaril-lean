module

public import Silmaril.Semantics.Pomset.Core.Defs
public import Silmaril.Semantics.Pomset.Thms
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Set.Finite.Basic

/-! # Cardinality and finite past under maps and composition -/

public section

namespace Silmaril.Proofs.Semantics.Pomset.Core

open Silmaril.Semantics Silmaril.Semantics.Pomset

universe u v w
variable {L : Type v} {P : Pomset.{u} L} {Q : Pomset.{w} L}

theorem pullback_pastFinite (f : P.E ↪ Q.E)
    (hf : ∀ {a b}, P.lt a b → Q.lt (f a) (f b)) (h : Q.PastFinite) : P.PastFinite := by
  intro b
  have hs : (Q.below (f b)).Finite := h (f b)
  exact (hs.preimage_embedding f).subset (fun _ ha => hf ha)

theorem pullback_locallyFinite (f : P.E ↪ Q.E)
    (hf : ∀ {a b}, P.lt a b → Q.lt (f a) (f b)) (h : Q.LocallyFinite) : P.LocallyFinite := by
  have hle {a b} (hab : P.le a b) : Q.le (f a) (f b) := hab.imp (congrArg f) hf
  intro a b
  exact ((h (f a) (f b)).preimage_embedding f).subset (fun _ hc => ⟨hle hc.1, hle hc.2⟩)

variable (P Q : Pomset.{u} L)

theorem finite_sum_iff : Finite (P.E ⊕ Q.E) ↔ Finite P.E ∧ Finite Q.E := by
  constructor
  · intro h
    exact ⟨Finite.sum_left Q.E, Finite.sum_right P.E⟩
  · rintro ⟨hp, hq⟩
    infer_instance

theorem finite_seq_iff : Finite (P.seq Q).E ↔ Finite P.E ∧ Finite Q.E := by
  by_cases hp : Finite P.E
  · exact (finite_iff_of_iso (seqOfFinite P Q hp)).trans (finite_sum_iff P Q)
  · rw [finite_iff_of_iso (seqOfInfinite P Q hp)]
    simp [hp]

theorem pastFinite_par_iff : (P.par Q).PastFinite ↔ P.PastFinite ∧ Q.PastFinite := by
  constructor
  · intro h
    exact ⟨pullback_pastFinite (Q := P.par Q) ⟨Sum.inl, Sum.inl_injective⟩ id h,
      pullback_pastFinite (Q := P.par Q) ⟨Sum.inr, Sum.inr_injective⟩ id h⟩
  · exact fun h => FiniteHeight.par h.1 h.2

theorem pastFinite_concat_iff :
    (P.concat Q).PastFinite ↔ P.PastFinite ∧ Q.PastFinite ∧ (Nonempty Q.E → Finite P.E) := by
  constructor
  · intro h
    refine ⟨pullback_pastFinite (Q := P.concat Q) ⟨Sum.inl, Sum.inl_injective⟩ id h,
      pullback_pastFinite (Q := P.concat Q) ⟨Sum.inr, Sum.inr_injective⟩ id h, ?_⟩
    rintro ⟨b⟩
    have := h (.inr b)
    exact Finite.of_injective (fun a : P.E => (⟨.inl a, trivial⟩ : (P.concat Q).below (.inr b)))
      (fun _ _ e => Sum.inl_injective (congrArg Subtype.val e))
  · rintro ⟨hp, hq, hf⟩
    by_cases hn : Nonempty Q.E
    · have := hf hn
      exact FiniteHeight.concat hp hq
    · -- With an empty right operand the two sum orders agree.
      refine pullback_pastFinite (P := P.concat Q) (Q := P.par Q)
        (Function.Embedding.refl _) ?_ (FiniteHeight.par hp hq)
      rintro (a | a) (b | b) hab
      · exact hab
      · exact (hn ⟨b⟩).elim
      · exact (hn ⟨a⟩).elim
      · exact hab

theorem pastFinite_seq_iff :
    (P.seq Q).PastFinite ↔ P.PastFinite ∧ (Finite P.E → Q.PastFinite) := by
  by_cases hp : Finite P.E
  · let e := seqOfFinite P Q hp
    have h : (P.seq Q).PastFinite ↔ (P.concat Q).PastFinite :=
      ⟨FiniteHeight.of_iso e, FiniteHeight.of_iso e.symm⟩
    simp [h, pastFinite_concat_iff, hp]
  · let e := seqOfInfinite P Q hp
    have h : (P.seq Q).PastFinite ↔ P.PastFinite :=
      ⟨FiniteHeight.of_iso e, FiniteHeight.of_iso e.symm⟩
    simp [h, hp]

end Silmaril.Proofs.Semantics.Pomset.Core
