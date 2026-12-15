module

public import Silmaril.Semantics.PwT.MergedReads.Defs
public import Silmaril.Semantics.PwT.StoreSkip.Thms
import Silmaril.Proofs.Semantics.PwT.MergedReads

public section

namespace Silmaril.Semantics.PwT

/-! ## Two sequential applications of R4 -/

variable {α : ThreadId} {r s : Reg} {x : Loc} {d f : Event} {L : Model}

/-- Coq guard coverage forces the only listed name to be active in every world. -/
theorem read_single {μ : Mode} {v : Event → Value} {g : Event → Formula}
    (rd : Read L α r μ x v g) (one : ∀ e, e ∈ L.events ↔ e = d)
    (D : EventSet) (p : Formula) (w : World) :
    (L.transform D p).Holds w ↔
      ((w.q x → v d = w.ereg d ∨ (¬ D d ∧ w.loc x = w.ereg d)) →
        p.Holds (w.setReg r (w.ereg d))) :=
  Proofs.Semantics.PwT.read_single rd one D p w

theorem TwoReads.denotes (t : TwoReads α r s x d f L) :
    Denotes α (.seq (.read r x .relaxed) (.read s x .relaxed)) L :=
  Proofs.Semantics.PwT.TwoReads.denotes t

theorem TwoReads.names (t : TwoReads α r s x d f L) (e : Event) :
    e ∈ L.events ↔ e = d ∨ e = f :=
  Proofs.Semantics.PwT.TwoReads.names t e

theorem TwoReads.labels (t : TwoReads α r s x d f L) :
    L.label d = ⟨.load false .relaxed x (t.u d), α⟩ ∧
    L.label f = ⟨.load false .relaxed x (t.v f), α⟩ :=
  Proofs.Semantics.PwT.TwoReads.labels t

theorem TwoReads.shared_value (t : TwoReads α r s x d f L) (shared : d = f) : t.u d = t.v f :=
  Proofs.Semantics.PwT.TwoReads.shared_value t shared

/-- S4 keeps D in both factors. Register updates leave Q, x and
both event registers unchanged, even if the names coincide. -/
theorem TwoReads.transform (t : TwoReads α r s x d f L) (D : EventSet) (p : Formula) (w : World) :
    (L.transform D p).Holds w ↔
      ((w.q x → t.u d = w.ereg d ∨ (¬ D d ∧ w.loc x = w.ereg d)) →
       (w.q x → t.v f = w.ereg f ∨ (¬ D f ∧ w.loc x = w.ereg f)) →
        p.Holds ((w.setReg r (w.ereg d)).setReg s (w.ereg f))) :=
  Proofs.Semantics.PwT.TwoReads.transform t D p w

/-- Shared reads have the transformer of a read followed by a copy from r to s,
on all postconditions. This alone does not compare S3 preconditions. -/
theorem TwoReads.shared_transform (t : TwoReads α r s x d f L) (shared : d = f)
    (D : EventSet) (p : Formula) :
    (L.transform D p).Equiv (t.first.transform D (p.substReg s (.reg r))) :=
  Proofs.Semantics.PwT.TwoReads.shared_transform t shared D p

/-- Label consistency sees only the two recorded values. It cannot
decide whether an edge is needed for completeness. -/
theorem TwoReads.consistent_iff (t : TwoReads α r s x d f L) (regs : r ≠ s) (D : EventSet) :
    L.Consistent (L.transform D (.eqEE (.reg r) (.reg s))) ↔ t.u d = t.v f :=
  Proofs.Semantics.PwT.TwoReads.consistent_iff t regs D

/-- Universal initialized valuations range over free event registers.
Distinct names can vary independently. Both must be indexed when the
matching label value differs from the initializer. -/
theorem TwoReads.eq_afterInit_iff (t : TwoReads α r s x d f L) (regs : r ≠ s) (i : Value)
    (D : EventSet) :
    (∀ w, (L.transform D (.eqEE (.reg r) (.reg s))).Holds (afterInit w x i)) ↔
      t.u d = t.v f ∧ (d = f ∨ i = t.u d ∨ (D d ∧ D f)) :=
  Proofs.Semantics.PwT.TwoReads.eq_afterInit_iff t regs i D

/-! ## Membership and completeness after initialization -/

/-- With weakest R3 the initialized prefix is a complete statement
denotation. S3 transforms the right read at full left support. -/
theorem TwoReads.initialized (t : TwoReads α r s x d f L) {I H : Model} {i : Value} {v : Event → Value}
    (wr : Write I α x (.val i) .relaxed v) (full : I.Complete) (seq : Seq H I L)
    (left : (t.first.pre d).Equiv (.q x)) (right : (t.second.pre f).Equiv (.q x)) :
    Denotes α (.seq (.write x .relaxed (.val i)) (.seq (.read r x .relaxed) (.read s x .relaxed))) H ∧
      H.Complete :=
  Proofs.Semantics.PwT.TwoReads.initialized t wr full seq left right

/-- Necessity for any then arm with such a store, even with stronger
preconditions. The prefix itself need not be assumed complete. -/
theorem TwoReads.store_required (t : TwoReads α r s x d f L) (regs : r ≠ s)
    {I H T A B P : Model} {i k : Value} {v : Event → Value} {y : Loc} {e : Event}
    (locs : x ≠ y) (wr : Write I α x (.val i) .relaxed v) (init : I.Complete)
    (seq : Seq H I L) (br : Branch T A B (.eqEE (.reg r) (.reg s))) (sk : Skip B)
    (out : Seq P H T) (full : P.Complete) (he : e ∈ A.events)
    (label : A.label e = ⟨.store .plain .relaxed y k, α⟩) :
    t.u d = t.v f ∧ (d = f ∨ i = t.u d ∨ (P.dep d e ∧ P.dep f e)) :=
  Proofs.Semantics.PwT.TwoReads.store_required t regs locs wr init seq br sk out full he label

/-- Exact completeness with the formula guard r = s, a singleton
unconditional literal WRITE or its empty alternative, and skip.
The prefix and initializer must be complete. The order is the
result's strict order, with no assumption about an edge between reads. -/
theorem TwoReads.store_iff (t : TwoReads α r s x d f L) (regs : r ≠ s)
    {I H T B P : Model} {i k : Value} {v : Event → Value} {y : Loc} {e : Event} {present : Bool}
    (locs : x ≠ y) (wr : Write I α x (.val i) .relaxed v) (init : I.Complete)
    (seq : Seq H I L) (full : H.Complete)
    (br : Branch T (optionalLiteral e α y k present) B (.eqEE (.reg r) (.reg s)))
    (sk : Skip B) (out : Seq P H T) :
    P.Complete ↔ if present then
      t.u d = t.v f ∧ (d = f ∨ i = t.u d ∨ (P.dep d e ∧ P.dep f e))
      else t.u d ≠ t.v f :=
  Proofs.Semantics.PwT.TwoReads.store_iff t regs locs wr init seq full br sk out

/-- With a single shared name the same initialized result can sequence
the then arm directly. This compares the entire relation, including S4
at every index. The else arm must be skip. -/
theorem TwoReads.shared_then (t : TwoReads α r s x d d L)
    {I H T A B P : Model} {i : Value} {v : Event → Value}
    (wr : Write I α x (.val i) .relaxed v) (init : I.Complete) (seq : Seq H I L)
    (br : Branch T A B (.eqEE (.reg r) (.reg s))) (sk : Skip B) (out : Seq P H T) :
    Seq P H A :=
  Proofs.Semantics.PwT.TwoReads.shared_then t wr init seq br sk out

/-! ## Redundant read elimination -/

/-- Restricted §9.1 inclusion for the same result model. The first read
has one name and weakest R3. The second read can reuse its label. -/
theorem redundant_read_single {A B : Model} {u : Event → Value} {g : Event → Formula}
    (rd : Read A α r .relaxed x u g) (one : ∀ e, e ∈ A.events ↔ e = d)
    (weak : (A.pre d).Equiv (.q x)) (assign : Assign B s (.reg r)) (out : Seq L A B) :
    Denotes α (.seq (.read r x .relaxed) (.read s x .relaxed)) L :=
  Proofs.Semantics.PwT.redundant_read_single rd one weak assign out

/-- Coq permits a stronger R3 than the draft. Even with a label-consistent
precondition, the bare read/copy result need not denote two reads.
This counterexample concerns unrestricted membership and is incomplete. -/
theorem redundant_read_obstruction (α : ThreadId) (r s : Reg) (x : Loc) :
    ∃ P : Model, P.events = [1] ∧ P.Consistent (P.pre 1) ∧ ¬ P.Complete ∧
      Denotes α (.seq (.read r x .relaxed) (.assign s (.reg r))) P ∧
      ¬ Denotes α (.seq (.read r x .relaxed) (.read s x .relaxed)) P :=
  Proofs.Semantics.PwT.redundant_read_obstruction α r s x

end Silmaril.Semantics.PwT
