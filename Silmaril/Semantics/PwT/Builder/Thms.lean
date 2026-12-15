module

public import Silmaril.Semantics.PwT.Builder.Defs
public import Silmaril.Semantics.PwT.Sequence.Thms
import Silmaril.Proofs.Semantics.PwT.Builder

public section

namespace Silmaril.Semantics.PwT

/-! ## Properties independent of the proposed relation -/

/-- Coq supplies operand well-formedness via `denotes_wf`. Its equation
P12 = t is eliminated by stating the conclusions on the builder itself. -/
theorem SeqBuilder.props (q : SeqBuilder) (a : q.left.WF) (b : q.right.WF)
    (agree : q.Agree) : q.Props :=
  Proofs.Semantics.PwT.SeqBuilder.props q a b agree

/-- The proposed relation affects only κ on the union. For all other
fields use the well-formed model built with the empty order. -/
theorem SeqBuilder.partial_wf (q : SeqBuilder) (a : q.left.WF) (b : q.right.WF)
    (agree : q.Agree) : q.PartialWF :=
  Proofs.Semantics.PwT.SeqBuilder.partial_wf q a b agree

/-! ## Exact recovery in the public pomset -/

theorem SeqBuilder.realize_spec (q : SeqBuilder) (h : q.IsOrder) :
    q.Realizes (q.realize h) :=
  Proofs.Semantics.PwT.SeqBuilder.realize_spec q h

/-- No consistency or overlap assumption is needed to represent the fields. -/
theorem SeqBuilder.realizable_iff (q : SeqBuilder) :
    (∃ P, q.Realizes P) ↔ q.IsOrder :=
  Proofs.Semantics.PwT.SeqBuilder.realizable_iff q

theorem SeqBuilder.realize_seq_iff (q : SeqBuilder) (h : q.IsOrder)
    (a : q.left.WF) (b : q.right.WF) :
    Seq (q.realize h) q.left q.right ↔ q.Compatible :=
  Proofs.Semantics.PwT.SeqBuilder.realize_seq_iff q h a b

/-! ## Completeness of the builder for relational sequencing -/

/-- Rebuild any sequential result from the same order. The result list
may enumerate the union differently and the logical fields may differ
syntactically, so recovery here uses name-preserving equivalence. -/
theorem SeqBuilder.rebuild (q : SeqBuilder) {P : Model} (dep : q.dep = P.dep)
    (s : Seq P q.left q.right) :
    q.Compatible ∧ ∃ h : q.IsOrder, P.Equivalent (q.realize h) :=
  Proofs.Semantics.PwT.SeqBuilder.rebuild q dep s

/-- Exact membership at the given result, allowing shared names and
arbitrary enumerations of the same support. -/
theorem denotes_seq_iff_builder (α : ThreadId) (s t : Stmt) (P : Model) :
    Denotes α (.seq s t) P ↔ ∃ (q : SeqBuilder) (h : q.IsOrder),
      Denotes α s q.left ∧ Denotes α t q.right ∧ q.Compatible ∧ P.Equivalent (q.realize h) :=
  Proofs.Semantics.PwT.denotes_seq_iff_builder α s t P

end Silmaril.Semantics.PwT
