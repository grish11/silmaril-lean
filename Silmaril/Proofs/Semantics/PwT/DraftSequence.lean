module

public import Silmaril.Semantics.PwT.DraftSequence.Defs
public import Silmaril.Semantics.PwT.Sequence.Thms

public section

namespace Silmaril.Proofs.Semantics.PwT
open Silmaril.Semantics Silmaril.Semantics.PwT

variable {a : DraftRead} {P A B : Model}

/-! ## Transport over a fixed finite value domain -/

/-- Only index membership on the operand and postcondition truth on
the value domain matter. No global equivalence is needed. -/
theorem DraftRead.LawsOn.transport (law : a.LawsOn A) {C D : EventSet} {p q : Formula}
    (same : ∀ e ∈ A.events, C e ↔ D e) (eqv : a.EquivOn p q) :
    a.EquivOn (A.transform C p) (A.transform D q) := by
  intro w dom
  have idx : (A.transform C p).Holds w ↔ (A.transform D p).Holds w :=
    ⟨law.index C D (fun e hc he => (same e he).mp hc) p w dom,
     law.index D C (fun e hd he => (same e he).mpr hd) p w dom⟩
  exact idx.trans ⟨law.mono D (fun v dv => (eqv v dv).mp) w dom,
    law.mono D (fun v dv => (eqv v dv).mpr) w dom⟩

/-- At a retained name, §4.7's index in the ambient model and in
the induced operand give equivalent transformer applications. -/
theorem DraftRead.LawsOn.project_index (law : a.LawsOn A) (proj : Projects P A)
    (e : Event) (he : e ∈ A.events) (p : Formula) :
    a.EquivOn (A.transform (if (P.label e).isRead then P.support else fun d => P.dep d e) p)
      (A.transform (if (A.label e).isRead then A.support else fun d => A.dep d e) p) := by
  apply DraftRead.LawsOn.transport law _ (fun _ _ => Iff.rfl)
  rw [proj.label e he]
  split
  · exact fun d hd => iff_of_true (proj.sub d hd) hd
  · exact fun d hd => proj.order d hd e he

/-! ## Logical closure and termination -/

/-- S4 composes the two finite-domain families. S5 and operand
M5a imply result M5a without assuming preservation of truth. -/
theorem DraftRead.SeqOn.lawsOn (s : a.SeqOn P A B) : a.LawsOn P := by
  have step (D : EventSet) (p : Formula) (w : World) (dom : a.InDomain w) :
      (P.transform D p).Holds w ↔ (A.transform D (B.transform D p)).Holds w :=
    s.transform D p w dom
  refine ⟨s.outside, ?_, ?_, ?_, ?_, ?_⟩
  · intro D p q w dom
    rw [step _ _ w dom, holds_conj, step _ _ w dom, step _ _ w dom,
      DraftRead.LawsOn.transport s.left (C := D) (D := D) (fun _ _ => Iff.rfl) (s.right.conj D p q) w dom,
      s.left.conj _ _ _ w dom, holds_conj]
  · intro D p q w dom
    rw [step _ _ w dom, holds_disj, step _ _ w dom, step _ _ w dom,
      DraftRead.LawsOn.transport s.left (C := D) (D := D) (fun _ _ => Iff.rfl) (s.right.disj D p q) w dom,
      s.left.disj _ _ _ w dom, holds_disj]
  · intro D p q ent w dom
    rw [step _ _ w dom, step _ _ w dom]
    exact s.left.mono D (s.right.mono D ent) w dom
  · intro C D sub p w dom
    rw [step _ _ w dom, step _ _ w dom]
    have l := s.left.index C D (fun e hc he => sub e hc ((s.union.events e).mpr (.inl he)))
    have r := s.right.index C D (fun e hc he => sub e hc ((s.union.events e).mpr (.inr he)))
    exact fun test => s.left.mono D (r p) w dom (l _ w dom test)
  · intro w dom t
    rw [s.termination w dom, seqTerm, holds_conj] at t
    rw [step _ _ w dom]
    have l := s.left.index A.support P.support (fun e _ he => (s.union.events e).mpr (.inl he))
    have r := s.right.index B.support P.support (fun e _ he => (s.union.events e).mpr (.inr he))
    exact s.left.mono P.support (fun v dv endB => r _ v dv (s.right.term v dv endB))
      w dom (l _ w dom t.2)

/-- Given both derivations, S4 agrees at every index and S5 agrees
on the finite domain. This does not compare S3 or assert either
derivation exists. -/
theorem DraftRead.SeqOn.rebracket_effects {C AB BC Q : Model}
    (ab : a.SeqOn AB A B) (l : a.SeqOn P AB C) (bc : a.SeqOn BC B C) (r : a.SeqOn Q A BC) :
    (∀ D p, a.EquivOn (P.transform D p) (Q.transform D p)) ∧ a.EquivOn P.termination Q.termination := by
  constructor
  · intro D p w dom
    rw [l.transform D p w dom, r.transform D p w dom]
    change (AB.transform D (C.transform D p)).Holds w ↔ (A.transform D (BC.transform D p)).Holds w
    rw [ab.transform _ _ w dom, DraftRead.LawsOn.transport ab.left (C := D) (D := D)
      (fun _ _ => Iff.rfl) (bc.transform D p) w dom]
    rfl
  · intro w dom
    have left : ∀ e ∈ A.events, AB.support e ↔ A.support e :=
      fun e he => iff_of_true ((ab.union.events e).mpr (.inl he)) he
    have right : ∀ e ∈ B.events, AB.support e ↔ B.support e :=
      fun e he => iff_of_true ((ab.union.events e).mpr (.inr he)) he
    have termC : a.EquivOn (B.transform AB.support C.termination) (B.transform B.support C.termination) :=
      DraftRead.LawsOn.transport ab.right right (fun _ _ => Iff.rfl)
    rw [l.termination w dom, r.termination w dom, seqTerm, seqTerm, holds_conj, holds_conj,
      ab.termination w dom, ab.transform _ _ w dom, seqFamily, Function.comp_apply,
      DraftRead.LawsOn.transport ab.left left termC w dom,
      DraftRead.LawsOn.transport ab.left (C := A.support) (D := A.support)
        (fun _ _ => Iff.rfl) bc.termination w dom, seqTerm, seqTerm,
      ab.left.conj _ _ _ w dom, holds_conj, holds_conj, and_assoc]

/-! ## The ordinary builder: coalescing and order reflection -/

/-- Purely structural. Shared names must agree on labels. The proposed
strict order must restrict exactly to each operand's order. -/
theorem DraftRead.shape_iff (A B : Model) (edge : Event → Event → Prop)
    (irr : ∀ e, ¬ edge e e) (trans : ∀ {d e f}, edge d e → edge e f → edge d f) :
    Union (buildSeq A B edge irr trans) A B ∧ LabelUnion (buildSeq A B edge irr trans) A B ↔
      (SeqBuilder.t A B edge).Compatible := by
  let M := buildSeq A B edge irr trans
  have restrict (X : Model) (sub : ∀ e ∈ X.events, e ∈ A.events ++ B.events) :
      (∀ d e, (d ∈ X.events ∧ e ∈ X.events ∧ M.dep d e) ↔ X.dep d e) ↔
        (∀ d ∈ X.events, ∀ e ∈ X.events, edge d e ↔ X.dep d e) := by
    have on (d : Event) (hd : d ∈ X.events) (e : Event) (he : e ∈ X.events) :
        M.dep d e ↔ edge d e := by simp only [M, buildSeq_dep, sub d hd, sub e he, true_and]
    constructor
    · intro h d hd e he
      simpa only [hd, he, true_and, on d hd e he] using h d e
    · intro h d e
      constructor
      · rintro ⟨hd, he, de⟩
        exact (h d hd e he).mp ((on d hd e he).mp de)
      · intro de
        obtain ⟨hd, he⟩ := dep_support X de
        exact ⟨hd, he, (on d hd e he).mpr ((h d hd e he).mpr de)⟩
  have left := restrict A (fun _ he => List.mem_append_left _ he)
  have right := restrict B (fun _ he => List.mem_append_right _ he)
  constructor
  · rintro ⟨u, l⟩
    exact ⟨fun e ha hb => (l.left e ha).symm.trans (l.right e hb), left.mp u.left, right.mp u.right⟩
  · intro h
    exact ⟨⟨fun _ => List.mem_append, left.mpr h.left, right.mpr h.right⟩,
      buildSeq_labels edge irr trans h.agree⟩

theorem DraftRead.buildOn_iff (wa : a.LawsOn A) (wb : a.LawsOn B) (edge : Event → Event → Prop)
    (irr : ∀ e, ¬ edge e e) (trans : ∀ {d e f}, edge d e → edge e f → edge d f) :
    a.SeqOn (DraftRead.buildOn A B edge irr trans) A B ↔ (SeqBuilder.t A B edge).Compatible := by
  rw [← DraftRead.shape_iff A B edge irr trans]
  constructor
  · intro s
    exact ⟨⟨s.union.events, s.union.left, s.union.right⟩, ⟨s.labels.left, s.labels.right⟩⟩
  · rintro ⟨u, l⟩
    refine ⟨wa, wb, ⟨u.events, u.left, u.right⟩, ⟨l.left, l.right⟩, fun _ he => ite_eq_right he,
      ?_, fun _ _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
    intro e he w _
    let M := buildSeq A B edge irr trans
    change e ∈ M.events at he
    change (if e ∈ M.events then DraftRead.seqCondition M A B e else Formula.ff).Holds w ↔
      (DraftRead.seqCondition M A B e).Holds w
    rw [ite_eq_left he]

/-! ## S3 outside the carrier -/

/-- Extending S3 to all names with Model's non-read default label
is equivalent to preservation of false at the empty index only. -/
theorem DraftRead.SeqOn.all_names_iff (s : a.SeqOn P A B) :
    (∀ e, a.EquivOn (P.pre e) (DraftRead.seqCondition P A B e)) ↔
      a.EquivOn (A.transform (fun _ => False) .ff) .ff := by
  have off (e : Event) (he : e ∉ P.events) :
      a.EquivOn (DraftRead.seqCondition P A B e) (A.transform (fun _ => False) .ff) := by
    have ha : e ∉ A.events := fun h => he ((s.union.events e).mpr (.inl h))
    have hb : e ∉ B.events := fun h => he ((s.union.events e).mpr (.inr h))
    have none : (fun d => P.dep d e) = (fun _ => False) :=
      funext fun d => propext (iff_false_intro (fun de => he (dep_support P de).2))
    intro w _
    simp [DraftRead.seqCondition, s.left.outside e ha, s.right.outside e hb,
      label_outside P e he, Action.defaultAction, Action.isRead, none]
  constructor
  · intro all w dom
    let e := Event.fresh P.events
    have he : e ∉ P.events := fun mem => Nat.lt_irrefl e (lt_fresh _ _ mem)
    rw [← off e he w dom, ← all e w dom, s.outside e he]
  · intro strict e w dom
    by_cases he : e ∈ P.events
    · exact s.pre e he w dom
    · rw [off e he w dom, strict w dom, s.outside e he]

end Silmaril.Proofs.Semantics.PwT
