module

public import Silmaril.Semantics.Pomset.Core.Defs
public import Silmaril.Semantics.Pomset.Thms
public import Silmaril.Semantics.Pomset.Split.Defs
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Logic.Equiv.Sum
import Mathlib.Data.Set.Finite.Basic
import Silmaril.Proofs.Semantics.Pomset.Core.Basic
import Silmaril.Proofs.Semantics.Pomset.Core.Prefix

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

theorem cardinalityEquiv_symm_finite (P : Pomset.{u} L) (h : Finite P.E) :
    (cardinalityEquiv L).symm P = .inl (P.toFinite h) :=
  (cardinalityEquiv L).symm_apply_eq.mpr rfl

theorem cardinalityEquiv_symm_infinite (P : Pomset.{u} L) (h : Infinite P.E) :
    (cardinalityEquiv L).symm P = .inr (P.toInfinite h) :=
  (cardinalityEquiv L).symm_apply_eq.mpr rfl

theorem not_iso_finite_infinite (A : FinitePomset.{u} L) (B : InfinitePomset.{w} L) :
    ¬ Nonempty (Iso A.toPomset B.toPomset) :=
  fun ⟨e⟩ => B.infinite.1 ((finite_iff_of_iso e).1 A.finite)

/-- A list gives one occurrence per position, even for repeated labels. -/
def FinitePomset.ofList (xs : List L) : FinitePomset.{0} L :=
  (Pomset.ofList xs).toFinite (by exact inferInstanceAs (Finite (Fin xs.length)))

/-- A stream gives infinitely many occurrences, even with a constant label. -/
def InfinitePomset.ofStream (f : ℕ → L) : InfinitePomset.{0} L :=
  (Pomset.ofStream f).toInfinite (by exact inferInstanceAs (Infinite (ULift.{0} ℕ)))

theorem pastFinite_ofStream (f : ℕ → L) : (ofStream f).PastFinite :=
  fun b => (Set.finite_lt_nat b.down).preimage ULift.down_injective.injOn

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

/-! ## Finite down-closed prefixes -/

theorem pastFinite_of_finite (h : Finite P.E) : P.PastFinite :=
  fun _ => inferInstance

theorem PastFinite.locallyFinite (h : P.PastFinite) : P.LocallyFinite :=
  fun _ b => (FinitePrefix.principal P b (h b)).finite.subset (fun _ hc => hc.2)

/-- A finite ambient pomset has a largest prefix. -/
def FinitePomset.fullPrefix (A : FinitePomset.{u} L) : FinitePrefix A.toPomset :=
  ⟨Set.univ, by have := A.finite; exact Set.finite_univ, fun _ _ => trivial⟩

def FinitePomset.fullPrefixIso (A : FinitePomset.{u} L) :
    Iso A.fullPrefix.toPomset A.toPomset where
  toEquiv := ⟨Subtype.val, fun a => ⟨a, trivial⟩, fun _ => rfl, fun _ => rfl⟩
  lt_iff _ _ := Iff.rfl
  label_eq _ := rfl

def Embedding.preimage (e : Embedding P Q) (D : FinitePrefix Q) : FinitePrefix P where
  events := {a | e.toEmbedding a ∈ D.events}
  finite := by exact D.finite.preimage_embedding e.toEmbedding
  down hab hb := D.down ((e.lt_iff _ _).2 hab) hb

/-- An isomorphism restricts to an isomorphism on corresponding prefixes. -/
def Iso.onPrefix (e : Iso P Q) (D : FinitePrefix Q) :
    Iso (e.toEmbedding.preimage D).toPomset D.toPomset :=
  e.induced (fun _ => Iff.rfl)

theorem FinitePrefix.directed (D F : FinitePrefix P) :
    ∃ G : FinitePrefix P, D.events ⊆ G.events ∧ F.events ⊆ G.events :=
  ⟨D.union F, fun _ => Or.inl, fun _ => Or.inr⟩

theorem FinitePrefix.inclusion_trans {D F : FinitePrefix P} (h : D.events ⊆ F.events) :
    (embeddingOfSubset h).trans F.inclusion = D.inclusion := rfl

theorem FinitePrefix.finite_below (D : FinitePrefix P) {b : P.E} (hb : b ∈ D.events) :
    (P.below b).Finite :=
  D.finite.subset (fun _ ha => D.down ha hb)

/-- The precise obstruction to seeing a given occurrence in any finite prefix. -/
theorem mem_finitePrefix_iff (P : Pomset.{u} L) (b : P.E) :
    (∃ D : FinitePrefix P, b ∈ D.events) ↔ (P.below b).Finite :=
  ⟨fun ⟨D, hb⟩ => D.finite_below hb, fun h => ⟨.principal P b h, Or.inl rfl⟩⟩

theorem pastFinite_iff_cover (P : Pomset.{u} L) :
    P.PastFinite ↔ ∀ b, ∃ D : FinitePrefix P, b ∈ D.events :=
  forall_congr' (fun b => (mem_finitePrefix_iff P b).symm)

/-- Generate a prefix using only the pasts of the specified events. -/
def FinitePrefix.generated (P : Pomset.{u} L) (s : Set P.E) (hs : s.Finite)
    (h : ∀ a ∈ s, (P.below a).Finite) : FinitePrefix P where
  events := P.downClosure s
  finite := by exact Proofs.Semantics.Pomset.Core.finite_downClosure hs h
  down := by exact Proofs.Semantics.Pomset.Core.downClosure_down

theorem subset_downClosure (P : Pomset.{u} L) (s : Set P.E) : s ⊆ P.downClosure s :=
  fun a ha => ⟨a, ha, Or.inl rfl⟩

theorem FinitePrefix.downClosure_subset (D : FinitePrefix P) {s : Set P.E}
    (hs : s ⊆ D.events) : P.downClosure s ⊆ D.events :=
  fun _ ⟨_, hb, hab⟩ => hab.elim (fun e => e.symm ▸ hs hb) (fun h => D.down h (hs hb))

theorem subset_finitePrefix_iff (P : Pomset.{u} L) (s : Set P.E) :
    (∃ D : FinitePrefix P, s ⊆ D.events) ↔ s.Finite ∧ ∀ a ∈ s, (P.below a).Finite :=
  ⟨fun ⟨D, hd⟩ => ⟨D.finite.subset hd, fun _ ha => D.finite_below (hd ha)⟩,
    fun ⟨hs, h⟩ => ⟨.generated P s hs h, P.subset_downClosure s⟩⟩

/-- Labels and comparisons can be read in the induced prefixes. -/
theorem label_eq_iff_prefix (h : P.PastFinite) (a : P.E) (l : L) :
    P.label a = l ↔ ∃ (D : FinitePrefix P) (ha : a ∈ D.events), D.toPomset.label ⟨a, ha⟩ = l :=
  ⟨fun hl => ⟨.principal P a (h a), Or.inl rfl, hl⟩, fun ⟨_, _, hl⟩ => hl⟩

theorem lt_iff_prefix (h : P.PastFinite) (a b : P.E) :
    P.lt a b ↔ ∃ (D : FinitePrefix P) (ha : a ∈ D.events) (hb : b ∈ D.events),
      D.toPomset.lt ⟨a, ha⟩ ⟨b, hb⟩ :=
  Proofs.Semantics.Pomset.Core.lt_iff_prefix h a b

theorem exhaustion_iff (P : Pomset.{u} L) :
    Nonempty (Exhaustion P) ↔ Countable P.E ∧ P.PastFinite :=
  Proofs.Semantics.Pomset.Core.exhaustion_iff P

/-- Every finite set, including every finite prefix, occurs inside a single stage. -/
theorem Exhaustion.cofinal (K : Exhaustion P) {s : Set P.E} (hs : s.Finite) :
    ∃ n, s ⊆ (K.stage n).events :=
  Proofs.Semantics.Pomset.Core.exhaustion_cofinal K hs

/-! ## Gluing compatible local maps -/

def Embedding.prefixFamily (e : Embedding P Q) : PrefixFamily P Q where
  map D := D.inclusion.trans e
  agree _ _ _ _ _ := rfl

namespace PrefixFamily

variable (f : PrefixFamily P Q) (h : P.PastFinite)

/-- The unique global embedding extending this family. No hypothesis on the target is needed. -/
def glue : Embedding P Q where
  toEmbedding := ⟨f.value h, by exact Proofs.Semantics.Pomset.Core.value_injective f h⟩
  lt_iff := by exact Proofs.Semantics.Pomset.Core.value_lt_iff f h
  label_eq a := (f.map (.principal P a (h a))).label_eq ⟨a, Or.inl rfl⟩

theorem glue_apply (D : FinitePrefix P) (a : D.toPomset.E) :
    (f.glue h).toEmbedding a.val = (f.map D).toEmbedding a :=
  Proofs.Semantics.Pomset.Core.value_eq f h D a.val a.property

theorem glue_unique (e : Embedding P Q)
    (he : ∀ (D : FinitePrefix P) (a : D.toPomset.E), e.toEmbedding a.val = (f.map D).toEmbedding a) :
    e = f.glue h :=
  Embedding.ext (Function.Embedding.ext (fun a => he (.principal P a (h a)) ⟨a, Or.inl rfl⟩))

theorem glue_surjective_iff :
    Function.Surjective (f.glue h).toEmbedding ↔ ∀ b, ∃ D a, (f.map D).toEmbedding a = b :=
  ⟨fun hs b => let ⟨a, ha⟩ := hs b; ⟨.principal P a (h a), ⟨a, Or.inl rfl⟩, ha⟩,
    Proofs.Semantics.Pomset.Core.value_surjective f h⟩

/-- Joint surjectivity promotes the glued embedding to an isomorphism. -/
noncomputable def glueIso (onto : ∀ b, ∃ D a, (f.map D).toEmbedding a = b) : Iso P Q :=
  (f.glue h).toIso ((f.glue_surjective_iff h).2 onto)

theorem glueIso_apply (onto : ∀ b, ∃ D a, (f.map D).toEmbedding a = b)
    (D : FinitePrefix P) (a : D.toPomset.E) :
    (f.glueIso h onto).toEquiv a.val = (f.map D).toEmbedding a :=
  f.glue_apply h D a

end PrefixFamily

end Silmaril.Semantics.Pomset
