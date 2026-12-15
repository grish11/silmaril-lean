module

import Silmaril.Semantics.Pomset.Core.Thms
import Mathlib.Data.Set.Finite.Basic

/-! # Regression tests for the public pomset core -/

namespace Silmaril.Semantics.Pomset

universe u

private abbrev discrete (α : Type u) : Pomset.{u} Unit where
  E := α
  lt _ _ := False
  lt_irrefl _ h := h
  lt_trans h _ := h
  label _ := ()

private theorem discrete_pastFinite (α : Type u) : (discrete α).PastFinite :=
  fun _ => Set.finite_empty

/-! ## Duplicate labels, independent universes and the direction of refinement -/

private abbrev pair := discrete (Fin 2)
private abbrev ordered := (FinitePomset.ofList [(), ()]).toPomset

example : ∃ a b : pair.E, a ≠ b ∧ pair.label a = pair.label b ∧ pair.Incomparable a b :=
  ⟨(0 : Fin 2), (1 : Fin 2), by decide, rfl, by simp [Incomparable, le, pair, discrete]⟩

example : Refinement pair ordered :=
  ⟨Equiv.refl _, fun h => h.elim, fun _ => rfl⟩

example : ¬ Nonempty (Iso pair ordered) := by
  rintro ⟨e⟩
  exact (e.symm.lt_iff (0 : Fin 2) (1 : Fin 2)).2 Nat.zero_lt_one

-- Restricting to the second event omits a cause.
example : ¬ ∃ D : FinitePrefix ordered, D.events = {(1 : Fin 2)} := by
  rintro ⟨D, hd⟩
  have h := D.down (a := (0 : Fin 2)) (b := (1 : Fin 2)) Nat.zero_lt_one
  rw [hd] at h
  exact Fin.zero_ne_one (h rfl)

-- Relabelling can identify labels while keeping both ordered occurrences.
example : (ofList [true, false]).relabel (fun _ => ()) = ordered := rfl

-- The label universe can be larger than the event universe and conversely.
example : (pair.relabel (fun _ => ℕ)).E = Fin 2 := rfl

example : Iso (discrete (ULift.{1} (Fin 2))) pair :=
  ⟨Equiv.ulift, fun _ _ => Iff.rfl, fun _ => rfl⟩

example (A : FinitePomset.{1} Unit) :
    (cardinalityEquiv Unit).symm A.toPomset = .inl A :=
  cardinalityEquiv_symm_finite A.toPomset A.finite

example (A : FinitePomset.{1} Unit) :
    A.fullPrefixIso.toEmbedding = A.fullPrefix.inclusion := rfl

/-! ## A genuinely infinite stream and the two sequential operations -/

private abbrev stream := (InfinitePomset.ofStream (fun _ => ())).toPomset

private theorem stream_infinite : Infinite stream.E :=
  (InfinitePomset.ofStream (fun _ => ())).infinite

example : Nonempty (Exhaustion stream) :=
  (exhaustion_iff stream).2 ⟨inferInstanceAs (Countable (ULift.{0} ℕ)), pastFinite_ofStream _⟩

example : ¬ (stream.concat (single ())).PastFinite :=
  fun h => stream_infinite.1 (((pastFinite_concat_iff _ _).1 h).2.2 ⟨PUnit.unit⟩)

example (Q : Pomset.{0} Unit) : (stream.seq Q).PastFinite :=
  (pastFinite_seq_iff _ _).2 ⟨pastFinite_ofStream _, fun h => (stream_infinite.1 h).elim⟩

example : (stream.concat empty).PastFinite :=
  (concatEmpty stream).pastFinite_iff.mpr (pastFinite_ofStream _)

example {Q : Pomset.{u} Unit} (e : Embedding stream Q) :
    e.prefixFamily.glue (pastFinite_ofStream _) = e :=
  (e.prefixFamily.glue_unique _ e (fun _ _ => rfl)).symm

example {Q : Pomset.{u} Unit} (f : PrefixFamily stream Q)
    (h : ∀ b, ∃ D a, (f.map D).toEmbedding a = b) : Infinite Q.E :=
  ((f.glueIso (pastFinite_ofStream _) h).infinite_iff).1 stream_infinite

/-! ## Countable and locally finite, but no event has finite past -/

private abbrev reverseNat : Pomset.{0} Unit where
  E := ℕ
  lt a b := b < a
  lt_irrefl := Nat.lt_irrefl
  lt_trans h k := Nat.lt_trans k h
  label _ := ()

example : Infinite reverseNat.E ∧ Countable reverseNat.E :=
  ⟨inferInstanceAs (Infinite ℕ), inferInstanceAs (Countable ℕ)⟩

example : reverseNat.LocallyFinite := by
  intro a b
  apply (Set.finite_le_nat a).subset
  rintro c ⟨h, _⟩
  exact h.elim (fun e => Nat.le_of_eq e.symm) Nat.le_of_lt

private theorem reverseNat_no_prefix (b : ℕ) : ¬ ∃ D : FinitePrefix reverseNat, b ∈ D.events := by
  intro h
  have : Finite (reverseNat.below b) := (mem_finitePrefix_iff _ _).mp h
  let f : ℕ → reverseNat.below b := fun n => ⟨b + 1 + n, by change b < b + 1 + n; omega⟩
  have := Finite.of_injective f (fun _ _ e => Nat.add_left_cancel (congrArg Subtype.val e))
  exact not_finite ℕ

-- Refinement can introduce infinitely many causes at every event.
example : Nonempty (Refinement (discrete ℕ) reverseNat) ∧
    (discrete ℕ).PastFinite ∧ ¬ reverseNat.PastFinite :=
  ⟨⟨⟨Equiv.refl _, fun h => h.elim, fun _ => rfl⟩⟩, discrete_pastFinite _,
    fun h => reverseNat_no_prefix 0 ((pastFinite_iff_cover _).mp h 0)⟩

/-! ## An uncountable antichain has directed recovery but no countable exhaustion -/

example : ∀ a, ∃ D : FinitePrefix (discrete (Set ℕ)), a ∈ D.events :=
  (pastFinite_iff_cover _).mp (discrete_pastFinite _)

example : ¬ Nonempty (Exhaustion (discrete (Set ℕ))) := by
  intro h
  have : Countable (Set ℕ) := ((exhaustion_iff _).mp h).1
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective f hf

end Silmaril.Semantics.Pomset
