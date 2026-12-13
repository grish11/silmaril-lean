module

public import Silmaril.Semantics.Pomset.Core.Defs
public import Mathlib.Basic.Countable.Defs
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.FiniteExhaustion

/-! # Recovery by directed families and by countable exhaustions -/

public section

namespace Silmaril.Proofs.Semantics.Pomset.Core

open Silmaril.Semantics Silmaril.Semantics.Pomset

universe u v w
variable {L : Type v} {P : Pomset.{u} L} {Q : Pomset.{w} L}

theorem finite_downClosure {s : Set P.E} (hs : s.Finite)
    (h : ∀ a ∈ s, (P.below a).Finite) : (P.downClosure s).Finite := by
  have hc : ∀ a ∈ s, (P.lowerClosure a).Finite := fun a ha => (h a ha).insert a
  apply (hs.biUnion hc).subset
  rintro a ⟨b, hb, hab⟩
  exact Set.mem_iUnion₂.mpr ⟨b, hb, hab⟩

theorem downClosure_down {s : Set P.E} {a b : P.E} (h : P.lt a b)
    (hb : b ∈ P.downClosure s) : a ∈ P.downClosure s := by
  obtain ⟨c, hc, hbc⟩ := hb
  exact ⟨c, hc, Or.inr (hbc.elim (fun e => e ▸ h) (P.lt_trans h))⟩

theorem pair_in_prefix (h : P.PastFinite) (a b : P.E) :
    ∃ D : FinitePrefix P, a ∈ D.events ∧ b ∈ D.events := by
  let A := FinitePrefix.principal P a (h a)
  let B := FinitePrefix.principal P b (h b)
  exact ⟨A.union B, Or.inl (Or.inl rfl), Or.inr (Or.inl rfl)⟩

theorem lt_iff_prefix (h : P.PastFinite) (a b : P.E) :
    P.lt a b ↔ ∃ (D : FinitePrefix P) (ha : a ∈ D.events) (hb : b ∈ D.events),
      D.toPomset.lt ⟨a, ha⟩ ⟨b, hb⟩ := by
  obtain ⟨D, ha, hb⟩ := pair_in_prefix h a b
  exact ⟨fun hab => ⟨D, ha, hb, hab⟩, fun ⟨_, _, _, hab⟩ => hab⟩

theorem exhaustion_iff (P : Pomset.{u} L) :
    Nonempty (Exhaustion P) ↔ Countable P.E ∧ P.PastFinite := by
  constructor
  · rintro ⟨K⟩
    constructor
    · apply Set.countable_univ_iff.mp
      apply (Set.countable_iUnion (fun n => (K.stage n).finite.countable)).mono
      exact fun a _ => Set.mem_iUnion.mpr (K.covers a)
    · intro a
      obtain ⟨n, ha⟩ := K.covers a
      exact (K.stage n).finite.subset (fun _ hb => (K.stage n).down hb ha)
  · rintro ⟨hc, h⟩
    let K := (Set.countable_univ_iff.mpr hc).finiteExhaustion
    let stage (n : ℕ) : FinitePrefix P :=
      ⟨P.downClosure (K n), finite_downClosure (K.finite n) (fun a _ => h a), downClosure_down⟩
    refine ⟨⟨stage, ?_, ?_⟩⟩
    · rintro m n hmn a ⟨b, hb, hab⟩
      exact ⟨b, K.mono hmn hb, hab⟩
    · intro a
      have ha : a ∈ ⋃ n, K n := by rw [K.iUnion_eq]; exact Set.mem_univ _
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
      exact ⟨n, a, hn, Or.inl rfl⟩

theorem exhaustion_cofinal (K : Exhaustion P) {s : Set P.E} (hs : s.Finite) :
    ∃ n, s ⊆ (K.stage n).events := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, Set.empty_subset _⟩
  | @insert a s _ _ ih =>
    obtain ⟨m, hm⟩ := K.covers a
    obtain ⟨n, hn⟩ := ih
    exact ⟨max m n, Set.insert_subset (K.nested (le_max_left m n) hm)
      (hn.trans (K.nested (le_max_right m n)))⟩

variable (f : PrefixFamily P Q) (h : P.PastFinite)

theorem value_eq (D : FinitePrefix P) (a : P.E) (ha : a ∈ D.events) :
    f.value h a = (f.map D).toEmbedding ⟨a, ha⟩ :=
  f.agree (FinitePrefix.principal P a (h a)) D a (Or.inl rfl) ha

theorem value_injective : Function.Injective (f.value h) := by
  intro a b hab
  obtain ⟨D, ha, hb⟩ := pair_in_prefix h a b
  rw [value_eq f h D a ha, value_eq f h D b hb] at hab
  exact congrArg Subtype.val ((f.map D).toEmbedding.injective hab)

theorem value_lt_iff (a b : P.E) : Q.lt (f.value h a) (f.value h b) ↔ P.lt a b := by
  obtain ⟨D, ha, hb⟩ := pair_in_prefix h a b
  rw [value_eq f h D a ha, value_eq f h D b hb]
  exact (f.map D).lt_iff _ _

theorem value_surjective (onto : ∀ b, ∃ D a, (f.map D).toEmbedding a = b) :
    Function.Surjective (f.value h) := by
  intro b
  obtain ⟨D, a, ha⟩ := onto b
  exact ⟨a.val, (value_eq f h D a.val a.property).trans ha⟩

end Silmaril.Proofs.Semantics.Pomset.Core
