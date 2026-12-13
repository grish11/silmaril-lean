module

public import Silmaril.Semantics.Pomset.Defs
public import Mathlib.Logic.Embedding.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# Labelled pomsets, maps and finite prefixes

`Pomset.{u} L` is already unrestricted in cardinality. We keep its event
identities, strict order and explicit `Iso` in the finite and infinite bundles.
-/

@[expose] public section

namespace Silmaril.Semantics.Pomset

universe u v w x y
variable {L : Type v} {M : Type y}

/-- A finite carrier, without a choice of enumeration. -/
structure FinitePomset (L : Type v) where
  toPomset : Pomset.{u} L
  finite : Finite toPomset.E

/-- A genuinely infinite carrier, without any countability assumption. -/
structure InfinitePomset (L : Type v) where
  toPomset : Pomset.{u} L
  infinite : Infinite toPomset.E

def toFinite (P : Pomset.{u} L) (h : Finite P.E) : FinitePomset.{u} L := ⟨P, h⟩

def toInfinite (P : Pomset.{u} L) (h : Infinite P.E) : InfinitePomset.{u} L := ⟨P, h⟩

/-- Finite strict past at each event. This is the existing SPARC convention. -/
abbrev PastFinite (P : Pomset.{u} L) : Prop := P.FiniteHeight

/-- Every closed order interval is finite. -/
def LocallyFinite (P : Pomset.{u} L) : Prop :=
  ∀ a b, Set.Finite {c | P.le a c ∧ P.le c b}

/-- An occurrence injection exhibiting an induced labelled suborder. -/
@[ext] structure Embedding (P : Pomset.{u} L) (Q : Pomset.{w} L) where
  toEmbedding : P.E ↪ Q.E
  lt_iff : ∀ a b, Q.lt (toEmbedding a) (toEmbedding b) ↔ P.lt a b
  label_eq : ∀ a, Q.label (toEmbedding a) = P.label a

/-- `Q` extends the constraints of `P` on exactly the same occurrences up to renaming. -/
structure Refinement (P : Pomset.{u} L) (Q : Pomset.{w} L) where
  toEquiv : P.E ≃ Q.E
  lt_imp : ∀ {a b}, P.lt a b → Q.lt (toEquiv a) (toEquiv b)
  label_eq : ∀ a, Q.label (toEquiv a) = P.label a

variable {P : Pomset.{u} L} {Q : Pomset.{w} L} {R : Pomset.{x} L}

def Iso.toEmbedding (e : Iso P Q) : Embedding P Q :=
  ⟨e.toEquiv.toEmbedding, e.lt_iff, e.label_eq⟩

def Iso.toRefinement (e : Iso P Q) : Refinement P Q :=
  ⟨e.toEquiv, fun h => (e.lt_iff _ _).2 h, e.label_eq⟩

def Refinement.toIso (e : Refinement P Q)
    (reflects : ∀ a b, Q.lt (e.toEquiv a) (e.toEquiv b) → P.lt a b) : Iso P Q :=
  ⟨e.toEquiv, fun a b => ⟨reflects a b, e.lt_imp⟩, e.label_eq⟩

noncomputable def Embedding.toIso (e : Embedding P Q)
    (onto : Function.Surjective e.toEmbedding) : Iso P Q :=
  ⟨Equiv.ofBijective e.toEmbedding ⟨e.toEmbedding.injective, onto⟩, e.lt_iff, e.label_eq⟩

def Embedding.refl (P : Pomset.{u} L) : Embedding P P :=
  ⟨Function.Embedding.refl _, fun _ _ => Iff.rfl, fun _ => rfl⟩

def Embedding.trans (e : Embedding P Q) (f : Embedding Q R) : Embedding P R where
  toEmbedding := e.toEmbedding.trans f.toEmbedding
  lt_iff a b := (f.lt_iff _ _).trans (e.lt_iff a b)
  label_eq a := (f.label_eq _).trans (e.label_eq a)

def Refinement.refl (P : Pomset.{u} L) : Refinement P P :=
  ⟨Equiv.refl _, fun h => h, fun _ => rfl⟩

def Refinement.trans (e : Refinement P Q) (f : Refinement Q R) : Refinement P R where
  toEquiv := e.toEquiv.trans f.toEquiv
  lt_imp h := f.lt_imp (e.lt_imp h)
  label_eq a := (f.label_eq _).trans (e.label_eq a)

def Iso.relabel (e : Iso P Q) (f : L → M) : Iso (P.relabel f) (Q.relabel f) :=
  ⟨e.toEquiv, e.lt_iff, fun a => congrArg f (e.label_eq a)⟩

def Embedding.relabel (e : Embedding P Q) (f : L → M) :
    Embedding (P.relabel f) (Q.relabel f) :=
  ⟨e.toEmbedding, e.lt_iff, fun a => congrArg f (e.label_eq a)⟩

def Refinement.relabel (e : Refinement P Q) (f : L → M) :
    Refinement (P.relabel f) (Q.relabel f) :=
  ⟨e.toEquiv, e.lt_imp, fun a => congrArg f (e.label_eq a)⟩

/-- Restriction to arbitrary occurrences need not be down-closed. -/
def inducedEmbedding (P : Pomset.{u} L) (S : P.E → Prop) : Embedding (P.induced S) P :=
  ⟨⟨Subtype.val, Subtype.val_injective⟩, fun _ _ => Iff.rfl, fun _ => rfl⟩

/-- The least down-set containing the specified occurrences. -/
def downClosure (P : Pomset.{u} L) (s : Set P.E) : Set P.E :=
  {a | ∃ b ∈ s, P.le a b}

/-- A finite down-set in a fixed ambient carrier. -/
structure FinitePrefix (P : Pomset.{u} L) where
  events : Set P.E
  finite : events.Finite
  down : ∀ {a b}, P.lt a b → b ∈ events → a ∈ events

namespace FinitePrefix

def empty (P : Pomset.{u} L) : FinitePrefix P :=
  ⟨∅, by exact Set.finite_empty, fun _ h => h⟩

def union (D F : FinitePrefix P) : FinitePrefix P :=
  ⟨D.events ∪ F.events, by exact D.finite.union F.finite,
    fun h => Or.imp (D.down h) (F.down h)⟩

/-- One event and its causes. Other events may have infinite past. -/
def principal (P : Pomset.{u} L) (b : P.E) (h : (P.below b).Finite) : FinitePrefix P where
  events := P.lowerClosure b
  finite := by exact h.insert b
  down hab hbc := .inr (hbc.elim (fun e => e ▸ hab) (P.lt_trans hab))

abbrev toPomset (D : FinitePrefix P) : Pomset.{u} L := P.induced (· ∈ D.events)

def toFinitePomset (D : FinitePrefix P) : FinitePomset.{u} L :=
  ⟨D.toPomset, D.finite⟩

def inclusion (D : FinitePrefix P) : Embedding D.toPomset P :=
  P.inducedEmbedding (· ∈ D.events)

def embeddingOfSubset {D F : FinitePrefix P} (h : D.events ⊆ F.events) :
    Embedding D.toPomset F.toPomset where
  toEmbedding := ⟨fun a => ⟨a.val, h a.property⟩,
    fun _ _ e => Subtype.ext (congrArg (fun x : F.events => x.val) e)⟩
  lt_iff _ _ := Iff.rfl
  label_eq _ := rfl

def relabel (D : FinitePrefix P) (f : L → M) : FinitePrefix (P.relabel f) :=
  ⟨D.events, D.finite, D.down⟩

end FinitePrefix

/-- Local embeddings into one target that agree on shared occurrences. -/
structure PrefixFamily (P : Pomset.{u} L) (Q : Pomset.{w} L) where
  map : (D : FinitePrefix P) → Embedding D.toPomset Q
  agree : ∀ D F a (hd : a ∈ D.events) (hf : a ∈ F.events),
    (map D).toEmbedding ⟨a, hd⟩ = (map F).toEmbedding ⟨a, hf⟩

/-- Evaluate at an occurrence using its smallest prefix. -/
def PrefixFamily.value (f : PrefixFamily P Q) (h : P.PastFinite) (a : P.E) : Q.E :=
  (f.map (FinitePrefix.principal P a (h a))).toEmbedding ⟨a, Or.inl rfl⟩

/-- A nested, possibly stationary, sequence of finite prefixes covering every occurrence. -/
structure Exhaustion (P : Pomset.{u} L) where
  stage : ℕ → FinitePrefix P
  nested : ∀ {m n}, m ≤ n → (stage m).events ⊆ (stage n).events
  covers : ∀ a, ∃ n, a ∈ (stage n).events

end Silmaril.Semantics.Pomset
