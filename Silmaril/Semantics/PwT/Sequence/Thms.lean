module

public import Silmaril.Semantics.PwT.Sequence.Defs
public import Silmaril.Semantics.PwT.Denotation.Thms
import Silmaril.Proofs.Semantics.PwT.Sequence

public section

namespace Silmaril.Semantics.PwT

/-! ## Restriction of the result order -/

theorem projects_left {P A B : Model} (u : Union P A B) (l : LabelUnion P A B) :
    Projects P A :=
  Proofs.Semantics.PwT.projects_left u l

theorem projects_right {P A B : Model} (u : Union P A B) (l : LabelUnion P A B) :
    Projects P B :=
  Proofs.Semantics.PwT.projects_right u l

theorem projects_trans {P A B : Model} (h : Projects P A) (k : Projects A B) :
    Projects P B :=
  Proofs.Semantics.PwT.projects_trans h k

/-- Restriction by name is the public core's induced subpomset. No
predecessor closure or trace linearization is required. -/
theorem projects_induced {P A : Model} (h : Projects P A) :
    Nonempty (Pomset.Iso A.core (P.core.induced (fun i => (P.index.symm i).val ∈ A.events))) :=
  Proofs.Semantics.PwT.projects_induced h

/-! ## Sequential builder -/

theorem buildSeq_label (A B : Model) (edge : Event → Event → Prop)
    (irr : ∀ e, ¬ edge e e) (trans : ∀ {a b c}, edge a b → edge b c → edge a c) (e : Event) :
    (buildSeq A B edge irr trans).label e = seqLabel A B e :=
  Proofs.Semantics.PwT.buildSeq_label A B edge irr trans e

theorem buildSeq_dep (A B : Model) (edge : Event → Event → Prop)
    (irr : ∀ e, ¬ edge e e) (trans : ∀ {a b c}, edge a b → edge b c → edge a c) (d e : Event) :
    (buildSeq A B edge irr trans).dep d e ↔
      d ∈ A.events ++ B.events ∧ e ∈ A.events ++ B.events ∧ edge d e :=
  Proofs.Semantics.PwT.buildSeq_dep A B edge irr trans d e

theorem buildSeq_labels {A B : Model} (edge : Event → Event → Prop)
    (irr : ∀ e, ¬ edge e e) (trans : ∀ {a b c}, edge a b → edge b c → edge a c)
    (agree : ∀ e ∈ A.events, e ∈ B.events → A.label e = B.label e) :
    LabelUnion (buildSeq A B edge irr trans) A B :=
  Proofs.Semantics.PwT.buildSeq_labels edge irr trans agree

/-- The logical part of SeqBuilder.partial_wf needs only well-formed
operands and label agreement on overlap. Order is strict by construction. -/
theorem buildSeq_wf {A B : Model} (wa : A.WF) (wb : B.WF)
    (edge : Event → Event → Prop) (irr : ∀ e, ¬ edge e e)
    (trans : ∀ {a b c}, edge a b → edge b c → edge a c)
    (agree : ∀ e ∈ A.events, e ∈ B.events → A.label e = B.label e) :
    (buildSeq A B edge irr trans).WF :=
  Proofs.Semantics.PwT.buildSeq_wf wa wb edge irr trans agree

/-- Exact criterion for the supplied strict order. Cross edges are free
subject to strictness and the two induced-order equalities. -/
theorem buildSeq_iff {A B : Model} (wa : A.WF) (wb : B.WF)
    (edge : Event → Event → Prop) (irr : ∀ e, ¬ edge e e)
    (trans : ∀ {a b c}, edge a b → edge b c → edge a c) :
    Seq (buildSeq A B edge irr trans) A B ↔
      (∀ e ∈ A.events, e ∈ B.events → A.label e = B.label e) ∧
      (∀ d ∈ A.events, ∀ e ∈ A.events, edge d e ↔ A.dep d e) ∧
      (∀ d ∈ B.events, ∀ e ∈ B.events, edge d e ↔ B.dep d e) :=
  Proofs.Semantics.PwT.buildSeq_iff wa wb edge irr trans

/-- Construct an intermediate witness by restricting the ambient order.
No disjointness or cross-product order is assumed. -/
theorem buildSeq_projects {P A B : Model} (a : Projects P A) (b : Projects P B)
    (wa : A.WF) (wb : B.WF) :
    Seq (buildSeq A B P.dep (dep_irrefl P) (dep_trans P)) A B ∧
      Projects P (buildSeq A B P.dep (dep_irrefl P) (dep_trans P)) :=
  Proofs.Semantics.PwT.buildSeq_projects a b wa wb

/-! ## A common dependency index for all projections

For a read we may use the ambient support in every factor. For a non-read
we may use the ambient strict predecessors. Agreement is needed only on
the factor's support, and only for a right event.
-/

/-! ## Rebracketing -/

/-- Both intermediate orders must be the induced orders. Membership in
the two outer compositions is then equivalent for the very same result. -/
theorem rebracket {P A B C AB BC : Model} (ab : Seq AB A B) (bc : Seq BC B C)
    (l : Projects P AB) (r : Projects P BC) : Seq P AB C ↔ Seq P A BC :=
  Proofs.Semantics.PwT.rebracket ab bc l r

theorem seq_assoc1 {α : ThreadId} {s t u : Stmt} {P : Model}
    (h : Denotes α (.seq (.seq s t) u) P) : Denotes α (.seq s (.seq t u)) P :=
  Proofs.Semantics.PwT.seq_assoc1 h

theorem seq_assoc2 {α : ThreadId} {s t u : Stmt} {P : Model}
    (h : Denotes α (.seq s (.seq t u)) P) : Denotes α (.seq (.seq s t) u) P :=
  Proofs.Semantics.PwT.seq_assoc2 h

/-- Lemma 4.5b for the Coq profile, without a disjointness premise. -/
theorem seq_assoc (α : ThreadId) (s t u : Stmt) (P : Model) :
    Denotes α (.seq s (.seq t u)) P ↔ Denotes α (.seq (.seq s t) u) P :=
  Proofs.Semantics.PwT.seq_assoc α s t u P

/-! ## Distributing a common suffix over a conditional -/

theorem distribute_suffix {P A B C AB AC BC : Model} {g : Formula}
    (outer : Seq P AB C) (h : Branch AB A B g) (ac : Seq AC A C) (bc : Seq BC B C)
    (l : Projects P AC) (r : Projects P BC) : Branch P AC BC g :=
  Proofs.Semantics.PwT.distribute_suffix outer h ac bc l r

/-- Lemma 4.6e, in the direction mechanized by IfClosure.v. -/
theorem if_closure {α : ThreadId} {e : Expr} {s t u : Stmt} {P : Model}
    (h : Denotes α (.seq (.ite e s t) u) P) :
    Denotes α (.ite e (.seq s u) (.seq t u)) P :=
  Proofs.Semantics.PwT.if_closure h

/-- The inclusion in Lemma 4.6c. The two branches may use identical names. -/
theorem if_same {α : ThreadId} {s : Stmt} {P : Model} (e : Expr) (h : Denotes α s P) :
    Denotes α (.ite e s s) P :=
  Proofs.Semantics.PwT.if_same e h

end Silmaril.Semantics.PwT
