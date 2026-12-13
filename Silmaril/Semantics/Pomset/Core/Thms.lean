module

public import Silmaril.Semantics.Pomset.Core.Defs
public import Silmaril.Semantics.Pomset.Thms
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Logic.Equiv.Sum
import Mathlib.Data.Set.Finite.Basic
import Silmaril.Proofs.Semantics.Pomset.Core.Basic

/-! # Cardinality, labelled maps, composition and recovery by finite prefixes -/

@[expose] public section

namespace Silmaril.Semantics.Pomset

universe u v w x y
variable {L : Type v} {M : Type x} {N : Type y} {P : Pomset.{u} L} {Q : Pomset.{w} L}

/-! ## Canonical conversions -/

@[simp] theorem toPomset_toFinite (P : Pomset.{u} L) (h : Finite P.E) :
    (P.toFinite h).toPomset = P := rfl

@[simp] theorem toPomset_toInfinite (P : Pomset.{u} L) (h : Infinite P.E) :
    (P.toInfinite h).toPomset = P := rfl

@[simp] theorem FinitePomset.toFinite_toPomset (A : FinitePomset.{u} L) :
    A.toPomset.toFinite A.finite = A := rfl

@[simp] theorem InfinitePomset.toInfinite_toPomset (A : InfinitePomset.{u} L) :
    A.toPomset.toInfinite A.infinite = A := rfl

/-- Forgetting evidence identifies the disjoint sum with all concrete pomsets.
The inverse uses classical case analysis on carrier finiteness. -/
noncomputable def cardinalityEquiv (L : Type v) :
    FinitePomset.{u} L ⊕ InfinitePomset.{u} L ≃ Pomset.{u} L :=
  letI := Classical.decPred (fun P : Pomset.{u} L => Finite P.E)
  let fin : FinitePomset.{u} L ≃ {P : Pomset.{u} L // Finite P.E} :=
    ⟨fun A => ⟨A.toPomset, A.finite⟩, fun p => p.val.toFinite p.property,
      fun _ => rfl, fun _ => rfl⟩
  let inf : InfinitePomset.{u} L ≃ {P : Pomset.{u} L // ¬ Finite P.E} :=
    ⟨fun A => ⟨A.toPomset, A.infinite.1⟩, fun p => p.val.toInfinite ⟨p.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  (fin.sumCongr inf).trans (Equiv.sumCompl _)

@[simp] theorem cardinalityEquiv_inl (A : FinitePomset.{u} L) :
    cardinalityEquiv L (.inl A) = A.toPomset := rfl

@[simp] theorem cardinalityEquiv_inr (A : InfinitePomset.{u} L) :
    cardinalityEquiv L (.inr A) = A.toPomset := rfl

theorem not_iso_finite_infinite (A : FinitePomset.{u} L) (B : InfinitePomset.{w} L) :
    ¬ Nonempty (Iso A.toPomset B.toPomset) :=
  fun ⟨e⟩ => B.infinite.1 ((finite_iff_of_iso e).1 A.finite)

/-! ## Preservation and reflection -/

theorem Embedding.le_iff (e : Embedding P Q) (a b : P.E) :
    Q.le (e.toEmbedding a) (e.toEmbedding b) ↔ P.le a b :=
  or_congr e.toEmbedding.injective.eq_iff (e.lt_iff a b)

theorem Embedding.finite (e : Embedding P Q) (h : Finite Q.E) : Finite P.E :=
  Finite.of_injective _ e.toEmbedding.injective

theorem Embedding.countable (e : Embedding P Q) (h : Countable Q.E) : Countable P.E :=
  e.toEmbedding.injective.countable

theorem Embedding.infinite (e : Embedding P Q) (h : Infinite P.E) : Infinite Q.E :=
  ⟨fun hq => h.1 (e.finite hq)⟩

theorem Embedding.pastFinite (e : Embedding P Q) (h : Q.PastFinite) : P.PastFinite :=
  Proofs.Semantics.Pomset.Core.pullback_pastFinite e.toEmbedding (fun h => (e.lt_iff _ _).2 h) h

theorem Embedding.locallyFinite (e : Embedding P Q) (h : Q.LocallyFinite) : P.LocallyFinite :=
  Proofs.Semantics.Pomset.Core.pullback_locallyFinite e.toEmbedding (fun h => (e.lt_iff _ _).2 h) h

theorem Refinement.pastFinite (e : Refinement P Q) (h : Q.PastFinite) : P.PastFinite :=
  Proofs.Semantics.Pomset.Core.pullback_pastFinite e.toEquiv.toEmbedding e.lt_imp h

theorem Refinement.locallyFinite (e : Refinement P Q) (h : Q.LocallyFinite) : P.LocallyFinite :=
  Proofs.Semantics.Pomset.Core.pullback_locallyFinite e.toEquiv.toEmbedding e.lt_imp h

theorem Iso.infinite_iff (e : Iso P Q) : Infinite P.E ↔ Infinite Q.E :=
  e.toEquiv.infinite_iff

theorem Iso.countable_iff (e : Iso P Q) : Countable P.E ↔ Countable Q.E :=
  e.toEquiv.countable_iff

theorem Iso.pastFinite_iff (e : Iso P Q) : P.PastFinite ↔ Q.PastFinite :=
  ⟨FiniteHeight.of_iso e, FiniteHeight.of_iso e.symm⟩

theorem Iso.locallyFinite_iff (e : Iso P Q) : P.LocallyFinite ↔ Q.LocallyFinite :=
  ⟨e.symm.toEmbedding.locallyFinite, e.toEmbedding.locallyFinite⟩

@[simp] theorem relabel_id (P : Pomset.{u} L) : P.relabel id = P := rfl

@[simp] theorem relabel_comp (P : Pomset.{u} L) (f : L → M) (g : M → N) :
    (P.relabel f).relabel g = P.relabel (g ∘ f) := rfl

theorem relabel_induced (P : Pomset.{u} L) (f : L → M) (S : P.E → Prop) :
    (P.induced S).relabel f = (P.relabel f).induced S := rfl

/-- Injective relabelling reflects labelled isomorphism on the same event bijection. -/
def Iso.ofRelabel {f : L → M} (hf : Function.Injective f)
    (e : Iso (P.relabel f) (Q.relabel f)) : Iso P Q :=
  ⟨e.toEquiv, e.lt_iff, fun a => hf (e.label_eq a)⟩

/-! ## Composition -/

section
variable (P Q : Pomset.{u} L)

theorem finite_par_iff : Finite (P.par Q).E ↔ Finite P.E ∧ Finite Q.E :=
  Proofs.Semantics.Pomset.Core.finite_sum_iff P Q

theorem finite_concat_iff : Finite (P.concat Q).E ↔ Finite P.E ∧ Finite Q.E :=
  Proofs.Semantics.Pomset.Core.finite_sum_iff P Q

theorem finite_seq_iff : Finite (P.seq Q).E ↔ Finite P.E ∧ Finite Q.E :=
  Proofs.Semantics.Pomset.Core.finite_seq_iff P Q

theorem pastFinite_par_iff : (P.par Q).PastFinite ↔ P.PastFinite ∧ Q.PastFinite :=
  Proofs.Semantics.Pomset.Core.pastFinite_par_iff P Q

/-- In the ordinal sum every right event has the entire left carrier in its past. -/
theorem pastFinite_concat_iff :
    (P.concat Q).PastFinite ↔ P.PastFinite ∧ Q.PastFinite ∧ (Nonempty Q.E → Finite P.E) :=
  Proofs.Semantics.Pomset.Core.pastFinite_concat_iff P Q

/-- The SPARC sequential operation omits the right operand after an infinite left one. -/
theorem pastFinite_seq_iff :
    (P.seq Q).PastFinite ↔ P.PastFinite ∧ (Finite P.E → Q.PastFinite) :=
  Proofs.Semantics.Pomset.Core.pastFinite_seq_iff P Q

end

end Silmaril.Semantics.Pomset
