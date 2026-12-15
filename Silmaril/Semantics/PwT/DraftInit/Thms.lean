module

public import Silmaril.Semantics.PwT.DraftInit.Defs
public import Silmaril.Semantics.PwT.DraftReadResult.Thms
public import Silmaril.Semantics.PwT.DraftSequence.Thms
import Silmaril.Proofs.Semantics.PwT.DraftInit

public section

namespace Silmaril.Semantics.PwT

variable {a : DraftRead} {α : ThreadId} {B P : Model} {h : Event} {i : Value}

/-! ## W1–W6 and domain preservation -/

theorem DraftRead.afterInit_inDomain (hi : i ∈ a.values) {w : World} (dom : a.InDomain w) :
    a.InDomain (afterInit w a.x i) :=
  Proofs.Semantics.PwT.DraftRead.afterInit_inDomain hi dom

theorem DraftRead.initWrite_eval (a : DraftRead) (α : ThreadId) (h : Event) (i : Value)
    (D : EventSet) (p : Formula) (w : World) :
    ((a.initWrite α h i).transform D p).Holds w ↔ p.Holds (afterInit w a.x i) :=
  Proofs.Semantics.PwT.DraftRead.initWrite_eval a α h i D p w

/-- W1 follows from singleton support. The W3 witness tt has no event
registers (W6). W4 and W5 use the disjunction of actual preconditions. -/
theorem DraftRead.initWrite_spec (a : DraftRead) (α : ThreadId) (h : Event) (i : Value) :
    (a.initWrite α h i).events = [h] ∧
    (a.initWrite α h i).label h = ⟨.store .plain .relaxed a.x i, α⟩ ∧
    ((a.initWrite α h i).pre h).Equiv (Formula.tt.conj (.eqEE (.val i) (.val i))) ∧
    (∀ D p, ((a.initWrite α h i).transform D p).Equiv
      (writePT a.x (.val i) (a.initWrite α h i).enabled p)) ∧
    (a.initWrite α h i).termination.Equiv (a.initWrite α h i).enabled :=
  Proofs.Semantics.PwT.DraftRead.initWrite_spec a α h i

theorem DraftRead.initWrite_complete (a : DraftRead) (α : ThreadId) (h : Event) (i : Value)
    (hi : i ∈ a.values) : a.CompleteOn (a.initWrite α h i) :=
  Proofs.Semantics.PwT.DraftRead.initWrite_complete a α h i hi

theorem DraftRead.Result.lawsOn (rd : a.Result α B) : a.LawsOn B :=
  Proofs.Semantics.PwT.DraftRead.Result.lawsOn rd

/-! ## S3, S4 and S5 at initialized worlds -/

/-- S2 rules out overlap between the store and any load. -/
theorem DraftRead.InitSeq.fresh (s : a.InitSeq α h i B P) : h ∉ B.events :=
  Proofs.Semantics.PwT.DraftRead.InitSeq.fresh s

theorem DraftRead.InitSeq.holds_pre (s : a.InitSeq α h i B P) (e : Event)
    {w : World} (dom : a.InDomain w) :
    (P.pre e).Holds w ↔ e = h ∨ (e ∈ B.events ∧ (a.guard e).Holds (afterInit w a.x i)) :=
  Proofs.Semantics.PwT.DraftRead.InitSeq.holds_pre s e dom

/-- The literal left transformer preserves false even at the empty
index. Consequently S3 on the carrier implies S3 at every name. -/
theorem DraftRead.initSeq_iff (rd : a.Result α B) (hi : i ∈ a.values) (h : Event) (P : Model) :
    a.InitSeq α h i B P ↔ a.SeqOn P (a.initWrite α h i) B :=
  Proofs.Semantics.PwT.DraftRead.initSeq_iff rd hi h P

/-- A literal left operand sets Qx and x before evaluating either
the continuation transformer or its termination. B may be any lawful
right operand. -/
theorem DraftRead.SeqOn.after_literal (s : a.SeqOn P (a.initWrite α h i) B)
    {w : World} (dom : a.InDomain w) :
    (∀ D p, (P.transform D p).Holds w ↔ (B.transform D p).Holds (afterInit w a.x i)) ∧
      (P.termination.Holds w ↔ B.termination.Holds (afterInit w a.x i)) :=
  Proofs.Semantics.PwT.DraftRead.SeqOn.after_literal s dom

theorem DraftRead.InitSeq.holds_transform (s : a.InitSeq α h i B P)
    (D : EventSet) (p : Formula) {w : World} (dom : a.InDomain w) :
    (P.transform D p).Holds w ↔ (B.transform D p).Holds (afterInit w a.x i) :=
  Proofs.Semantics.PwT.DraftRead.InitSeq.holds_transform s D p dom

/-- Even acquire and SC terminate here. Coverage persists after the
write and Qx is true, so κ(E) holds in the updated world. -/
theorem DraftRead.InitSeq.terminates (s : a.InitSeq α h i B P) {w : World} (dom : a.InDomain w) :
    P.termination.Holds w :=
  Proofs.Semantics.PwT.DraftRead.InitSeq.terminates s dom

/-- The two operands satisfy the finite-domain laws required by S4 and S5. -/
theorem DraftRead.InitSeq.lawsOn (s : a.InitSeq α h i B P) : a.LawsOn P :=
  Proofs.Semantics.PwT.DraftRead.InitSeq.lawsOn s

/-- Exactly one distinct read name is necessary and sufficient. This
counts occurrences, not list entries, and makes no RF assumption. -/
theorem DraftRead.InitSeq.complete_iff (s : a.InitSeq α h i B P) :
    a.CompleteOn P ↔ ∃! e, e ∈ B.events :=
  Proofs.Semantics.PwT.DraftRead.InitSeq.complete_iff s

/-- Completeness for a result given through the general sequencing API. -/
theorem DraftRead.SeqOn.init_complete_iff (s : a.SeqOn P (a.initWrite α h i) B)
    (rd : a.Result α B) (hi : i ∈ a.values) :
    a.CompleteOn P ↔ ∃! e, e ∈ B.events :=
  Proofs.Semantics.PwT.DraftRead.SeqOn.init_complete_iff s rd hi

/-! ## Realization by the ordinary builder -/

/-- Exactly S2 and the restriction of the supplied order to the
right operand remain to check. The left order is empty. -/
theorem DraftRead.buildInit_iff (rd : a.Result α B) (hi : i ∈ a.values) (h : Event)
    (edge : Event → Event → Prop) (irr : ∀ e, ¬ edge e e)
    (trans : ∀ {d e f}, edge d e → edge e f → edge d f) :
    a.InitSeq α h i B (a.buildInit α h i B edge irr trans) ↔
      h ∉ B.events ∧ ∀ d ∈ B.events, ∀ e ∈ B.events, edge d e ↔ B.dep d e :=
  Proofs.Semantics.PwT.DraftRead.buildInit_iff rd hi h edge irr trans

/-- The right order alone gives one witness without any cross edge. -/
theorem DraftRead.initSeq_exists (rd : a.Result α B) (hi : i ∈ a.values) (h : Event) :
    (∃ P, a.InitSeq α h i B P) ↔ h ∉ B.events :=
  Proofs.Semantics.PwT.DraftRead.initSeq_exists rd hi h

end Silmaril.Semantics.PwT
