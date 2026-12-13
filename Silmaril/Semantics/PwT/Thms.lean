module

public import Silmaril.Semantics.PwT.Defs
public import Silmaril.Semantics.PwT.Formula.Thms
import Silmaril.Proofs.Semantics.PwT.Transformer

public section

namespace Silmaril.Semantics.PwT

theorem lt_fresh (es : List Event) (e : Event) (he : e ∈ es) : e < Event.fresh es :=
  Proofs.Semantics.PwT.lt_fresh es e he

/-! ## Predicate transformers -/

variable {T U : Transformer}

theorem pt_respects (h : IsPT T) {p q : Formula} (eqv : p.Equiv q) :
    (T p).Equiv (T q) :=
  Proofs.Semantics.PwT.pt_respects h eqv

/-- It suffices to agree with one lawful transformer per valuation,
uniformly in the postcondition. -/
theorem pt_local (h : ∀ w, ∃ S : Transformer, IsPT S ∧ ∀ p, (T p).Holds w ↔ (S p).Holds w) :
    IsPT T :=
  Proofs.Semantics.PwT.pt_local h

theorem pt_ext (h : IsPT T) (eqv : ∀ p, (T p).Equiv (U p)) : IsPT U :=
  Proofs.Semantics.PwT.pt_ext h eqv

theorem pt_equiv (eqv : ∀ p, (T p).Equiv (U p)) : IsPT T ↔ IsPT U :=
  Proofs.Semantics.PwT.pt_equiv eqv

theorem pt_id : IsPT id :=
  Proofs.Semantics.PwT.pt_id

theorem pt_const (a : Formula) : IsPT (fun _ => a) :=
  Proofs.Semantics.PwT.pt_const a

theorem pt_comp (h : IsPT T) (k : IsPT U) : IsPT (T ∘ U) :=
  Proofs.Semantics.PwT.pt_comp h k

theorem pt_update (f : World → World) (h : ∀ w p, (T p).eval w = p.eval (f w)) :
    IsPT T :=
  Proofs.Semantics.PwT.pt_update f h

theorem pt_substReg (r : Reg) (m : Expr) : IsPT (Formula.substReg r m) :=
  Proofs.Semantics.PwT.pt_substReg r m

theorem pt_substLoc (x : Loc) (m : Expr) : IsPT (Formula.substLoc x m) :=
  Proofs.Semantics.PwT.pt_substLoc x m

theorem pt_substERegVal (e : Event) (v : Value) : IsPT (Formula.substERegVal e v) :=
  Proofs.Semantics.PwT.pt_substERegVal e v

theorem pt_substQ (x : Loc) (b : Formula) : IsPT (fun p => p.substQ x b) :=
  Proofs.Semantics.PwT.pt_substQ x b

theorem pt_write (x : Loc) (m : Expr) (b : Formula) : IsPT (writePT x m b) :=
  Proofs.Semantics.PwT.pt_write x m b

theorem pt_choose (g : Formula) (h : IsPT T) (k : IsPT U) : IsPT (choose g T U) :=
  Proofs.Semantics.PwT.pt_choose g h k

theorem pt_conj_left (g : Formula) (h : IsPT T) : IsPT (fun p => g.conj (T p)) :=
  Proofs.Semantics.PwT.pt_conj_left g h

theorem pt_conj_right (g : Formula) (h : IsPT T) : IsPT (fun p => (T p).conj g) :=
  Proofs.Semantics.PwT.pt_conj_right g h

theorem pt_disj (g : Formula) (h : IsPT T) : IsPT (fun p => g.disj (T p)) :=
  Proofs.Semantics.PwT.pt_disj g h

theorem pt_impl (g : Formula) (h : IsPT T) : IsPT (fun p => g.impl (T p)) :=
  Proofs.Semantics.PwT.pt_impl g h

theorem pt_split (g : Formula) (h : IsPT (fun p => g.impl (T p)))
    (k : IsPT (fun p => g.neg.impl (T p))) : IsPT T :=
  Proofs.Semantics.PwT.pt_split g h k

theorem pt_taut_impl_impl (h : IsPT T) (a b c : Formula) (ha : (T a).Tautology) :
    (T ((a.impl b).impl c)).Equiv (T (b.impl c)) :=
  Proofs.Semantics.PwT.pt_taut_impl_impl h a b c ha

theorem pt_conj_impl (a b : Formula) (h : IsPT T) (k : IsPT U)
    (disjoint : ¬ (a.conj b).Satisfiable) :
    IsPT (fun p => (a.impl (T p)).conj (b.impl (U p))) :=
  Proofs.Semantics.PwT.pt_conj_impl a b h k disjoint

@[simp] theorem holds_guarded {α : Type} (xs : List α) (g : α → Formula)
    (S : α → Transformer) (p : Formula) (w : World) :
    (guarded xs g S p).Holds w ↔ ∀ i ∈ xs, (g i).Holds w → (S i p).Holds w :=
  Proofs.Semantics.PwT.holds_guarded xs g S p w

theorem pt_guarded {α : Type} (xs : List α) (g : α → Formula) (S : α → Transformer)
    (ex : Exclusive xs g) (hs : ∀ i ∈ xs, IsPT (S i)) : IsPT (guarded xs g S) :=
  Proofs.Semantics.PwT.pt_guarded xs g S ex hs

/-! ## Dependency indices and sequencing -/

theorem family_agree {E : EventSet} {S : Family} (h : IsFamily E S) (C D : EventSet)
    (agree : ∀ e, E e → (C e ↔ D e)) (p : Formula) : (S C p).Equiv (S D p) :=
  Proofs.Semantics.PwT.family_agree h C D agree p

theorem family_seq {E F : EventSet} {S V : Family} (h : IsFamily E S) (k : IsFamily F V) :
    IsFamily (fun e => E e ∨ F e) (seqFamily S V) :=
  Proofs.Semantics.PwT.family_seq h k

/-- Associativity of S5. This concerns termination only. -/
theorem seqTerm_assoc {E F : EventSet} {S V : Family} (h : IsFamily E S) (k : IsFamily F V)
    (a b c : Formula) :
    (seqTerm (fun e => E e ∨ F e) (seqFamily S V) (seqTerm E S a b) c).Equiv
      (seqTerm E S a (seqTerm F V b c)) :=
  Proofs.Semantics.PwT.seqTerm_assoc h k a b c

/-- Adding predecessor edges can only weaken S3. No claim about well-formed
orders or closure of the whole denotation is needed here. -/
theorem seqPre_mono (left right : List Event) (label : Event → Action)
    (dep larger : Event → Event → Prop) (k₁ k₂ : Event → Formula) (S : Family) (e : Event)
    (h : IsFamily (· ∈ left) S) (le : ∀ d ∈ left, dep d e → larger d e) :
    (seqPre left right label dep k₁ k₂ S e).Entails
      (seqPre left right label larger k₁ k₂ S e) :=
  Proofs.Semantics.PwT.seqPre_mono left right label dep larger k₁ k₂ S e h le

/-! ## Reads -/

theorem pt_readCase (r : Reg) (x : Loc) (e : Event) (v : Value) (dep : Bool) :
    IsPT (readCase r x e v dep) :=
  Proofs.Semantics.PwT.pt_readCase r x e v dep

theorem readCase_mono (r : Reg) (x : Loc) (e : Event) (v : Value) (p : Formula) :
    (readCase r x e v false p).Entails (readCase r x e v true p) :=
  Proofs.Semantics.PwT.readCase_mono r x e v p

/-- R4 at a valuation, without partitioning the event list. -/
theorem holds_readPT (es : List Event) (r : Reg) (x : Loc) (v : Event → Value)
    (g : Event → Formula) (D : EventSet) [DecidablePred D] (s : Reg) (p : Formula) (w : World) :
    (readPT es r x v g D s p).Holds w ↔
      (∀ e ∈ es, (g e).Holds w → (readCase r x e (v e) (decide (D e)) p).Holds w) ∧
      ((∀ e ∈ es, ¬ (g e).Holds w) → (p.substReg r (.reg s)).Holds w) :=
  Proofs.Semantics.PwT.holds_readPT es r x v g D s p w

/-- R1 suffices for X1–X3 at a fixed fallback. No exhaustiveness or
no-duplicates premise is needed. -/
theorem pt_read (es : List Event) (r : Reg) (x : Loc) (v : Event → Value)
    (g : Event → Formula) (D : EventSet) [DecidablePred D] (s : Reg) (ex : Exclusive es g) :
    IsPT (readPT es r x v g D s) :=
  Proofs.Semantics.PwT.pt_read es r x v g D s ex

/-- The dependency-index law for R4 holds even without R1. -/
theorem readPT_mono (es : List Event) (r : Reg) (x : Loc) (v : Event → Value)
    (g : Event → Formula) (C D : EventSet) [DecidablePred C] [DecidablePred D]
    (s : Reg) (le : ∀ e ∈ es, C e → D e) (p : Formula) :
    (readPT es r x v g C s p).Entails (readPT es r x v g D s p) :=
  Proofs.Semantics.PwT.readPT_mono es r x v g C D s le p

/-- Any family satisfying R4 for even one fixed fallback obeys Definition 4.3
under R1. This says nothing about the remaining fields of `wf`. -/
theorem family_read {S : Family} (es : List Event) (r : Reg) (x : Loc) (v : Event → Value)
    (g : Event → Formula) (s : Reg) (ex : Exclusive es g)
    (r4 : ∀ D [DecidablePred D] p, (S D p).Equiv (readPT es r x v g D s p)) :
    IsFamily (· ∈ es) S :=
  Proofs.Semantics.PwT.family_read es r x v g s ex r4

/-- The artifact's universal fallback prevents an empty READ. Distinct
ordinary registers can have different values in the same world. -/
theorem readPT_empty_impossible (r : Reg) (x : Loc) (v : Event → Value)
    (g : Event → Formula) (D : EventSet) [DecidablePred D] (S : Transformer) :
    ¬ (∀ s p, (S p).Equiv (readPT [] r x v g D s p)) :=
  Proofs.Semantics.PwT.readPT_empty_impossible r x v g D S

/-- If the guards cover all worlds then the R4 formula is independent
of the fallback register, including when guards overlap. -/
theorem readPT_fallback (es : List Event) (r : Reg) (x : Loc) (v : Event → Value)
    (g : Event → Formula) (D : EventSet) [DecidablePred D] (s t : Reg)
    (cover : (Formula.disjList (es.map g)).Tautology) (p : Formula) :
    (readPT es r x v g D s p).Equiv (readPT es r x v g D t p) :=
  Proofs.Semantics.PwT.readPT_fallback es r x v g D s t cover p

end Silmaril.Semantics.PwT
