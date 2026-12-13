module

public import Silmaril.Semantics.PwT.DraftSequence.Defs
public import Silmaril.Semantics.PwT.Sequence.Thms
import Silmaril.Proofs.Semantics.PwT.DraftSequence

public section

namespace Silmaril.Semantics.PwT

variable {a : DraftRead} {P A B : Model}

/-! ## Transport over a fixed finite value domain -/

/-- Only index membership on the operand and postcondition truth on
the value domain matter. No global equivalence is needed. -/
theorem DraftRead.LawsOn.transport (law : a.LawsOn A) {C D : EventSet} {p q : Formula}
    (same : ∀ e ∈ A.events, C e ↔ D e) (eqv : a.EquivOn p q) :
    a.EquivOn (A.transform C p) (A.transform D q) :=
  Proofs.Semantics.PwT.DraftRead.LawsOn.transport law same eqv

/-- At a retained name, §4.7's index in the ambient model and in
the induced operand give equivalent transformer applications. -/
theorem DraftRead.LawsOn.project_index (law : a.LawsOn A) (proj : Projects P A)
    (e : Event) (he : e ∈ A.events) (p : Formula) :
    a.EquivOn (A.transform (if (P.label e).isRead then P.support else fun d => P.dep d e) p)
      (A.transform (if (A.label e).isRead then A.support else fun d => A.dep d e) p) :=
  Proofs.Semantics.PwT.DraftRead.LawsOn.project_index law proj e he p

/-! ## Logical closure and termination -/

/-- S4 composes the two finite-domain families. S5 and operand
M5a imply result M5a without assuming preservation of truth. -/
theorem DraftRead.SeqOn.lawsOn (s : a.SeqOn P A B) : a.LawsOn P :=
  Proofs.Semantics.PwT.DraftRead.SeqOn.lawsOn s

/-- Given both derivations, S4 agrees at every index and S5 agrees
on the finite domain. This does not compare S3 or assert either
derivation exists. -/
theorem DraftRead.SeqOn.rebracket_effects {C AB BC Q : Model}
    (ab : a.SeqOn AB A B) (l : a.SeqOn P AB C) (bc : a.SeqOn BC B C) (r : a.SeqOn Q A BC) :
    (∀ D p, a.EquivOn (P.transform D p) (Q.transform D p)) ∧ a.EquivOn P.termination Q.termination :=
  Proofs.Semantics.PwT.DraftRead.SeqOn.rebracket_effects ab l bc r

/-! ## The ordinary builder: coalescing and order reflection -/

/-- Purely structural. Shared names must agree on labels. The proposed
strict order must restrict exactly to each operand's order. -/
theorem DraftRead.shape_iff (A B : Model) (edge : Event → Event → Prop)
    (irr : ∀ e, ¬ edge e e) (trans : ∀ {d e f}, edge d e → edge e f → edge d f) :
    Union (buildSeq A B edge irr trans) A B ∧ LabelUnion (buildSeq A B edge irr trans) A B ↔
      (SeqBuilder.t A B edge).Compatible :=
  Proofs.Semantics.PwT.DraftRead.shape_iff A B edge irr trans

theorem DraftRead.buildOn_iff (wa : a.LawsOn A) (wb : a.LawsOn B) (edge : Event → Event → Prop)
    (irr : ∀ e, ¬ edge e e) (trans : ∀ {d e f}, edge d e → edge e f → edge d f) :
    a.SeqOn (DraftRead.buildOn A B edge irr trans) A B ↔ (SeqBuilder.t A B edge).Compatible :=
  Proofs.Semantics.PwT.DraftRead.buildOn_iff wa wb edge irr trans

/-! ## S3 outside the carrier -/

/-- Extending S3 to all names with Model's non-read default label
is equivalent to preservation of false at the empty index only. -/
theorem DraftRead.SeqOn.all_names_iff (s : a.SeqOn P A B) :
    (∀ e, a.EquivOn (P.pre e) (DraftRead.seqCondition P A B e)) ↔
      a.EquivOn (A.transform (fun _ => False) .ff) .ff :=
  Proofs.Semantics.PwT.DraftRead.SeqOn.all_names_iff s

end Silmaril.Semantics.PwT
