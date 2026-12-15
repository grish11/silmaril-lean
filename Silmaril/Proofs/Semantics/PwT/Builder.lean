module

public import Silmaril.Semantics.PwT.Builder.Defs
public import Silmaril.Semantics.PwT.Sequence.Thms

public section

namespace Silmaril.Proofs.Semantics.PwT
open Silmaril.Semantics Silmaril.Semantics.PwT

/-! ## Properties independent of the proposed relation -/

/-- Coq supplies operand well-formedness via `denotes_wf`. Its equation
P12 = t is eliminated by stating the conclusions on the builder itself. -/
theorem SeqBuilder.props (q : SeqBuilder) (a : q.left.WF) (b : q.right.WF)
    (agree : q.Agree) : q.Props := by
  have es (e : Event) : q.support e ↔ q.left.support e ∨ q.right.support e := List.mem_append
  refine ⟨a, b, es, ?_, ?_, ?_, ?_, ?_⟩
  · intro e h; simp [SeqBuilder.label, seqLabel, h]
  · intro e h
    by_cases ha : e ∈ q.left.events
    · simp [SeqBuilder.label, seqLabel, ha, agree e ha h]
    · simp [SeqBuilder.label, seqLabel, ha]
  · intro xs ys e he
    rw [theta_map_fst] at he
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp he).1).2
  · exact family_agree a.family _ _ (fun e h => by simp [es, h])
  · exact family_agree b.family _ _ (fun e h => by simp [es, h])

/-- The proposed relation affects only κ on the union. For all other
fields use the well-formed model built with the empty order. -/
theorem SeqBuilder.partial_wf (q : SeqBuilder) (a : q.left.WF) (b : q.right.WF)
    (agree : q.Agree) : q.PartialWF := by
  let Q := buildSeq q.left q.right (fun _ _ => False) (fun _ h => h) (fun h _ => h)
  have wf : Q.WF := buildSeq_wf a b _ _ _ agree
  have lbl : Q.label = q.label := funext (buildSeq_label _ _ _ _ _)
  have cons (p : Formula) : Q.Consistent p ↔ q.Consistent p := by
    unfold Model.Consistent Model.theta
    rw [lbl]
    rfl
  refine ⟨wf.family, ?_, wf.external, wf.term, ?_, ?_⟩
  · exact fun D p h => (cons p).mp (wf.reflects D p ((cons _).mpr h))
  · intro e he; rw [← lbl]; exact label_outside Q e he
  · intro e he w
    have ⟨ha, hb⟩ : e ∉ q.left.events ∧ e ∉ q.right.events := by
      simpa [SeqBuilder.events] using he
    simp [SeqBuilder.pre, seqPre, ha, hb]

/-! ## Exact recovery in the public pomset -/

theorem SeqBuilder.realize_spec (q : SeqBuilder) (h : q.IsOrder) :
    q.Realizes (q.realize h) := by
  let Q := q.realize h
  have lbl : Q.label = q.label := funext (buildSeq_label _ _ _ _ _)
  have dep : Q.dep = q.dep := by
    funext d e
    apply propext
    rw [show Q.dep d e ↔ d ∈ q.events ∧ e ∈ q.events ∧ q.dep d e from
      buildSeq_dep _ _ _ _ _ d e]
    exact ⟨fun r => r.2.2, fun r => ⟨(h.supported r).1, (h.supported r).2, r⟩⟩
  refine ⟨rfl, lbl, dep, ?_, rfl, rfl⟩
  change seqPre _ _ Q.label Q.dep _ _ _ = _
  rw [lbl, dep]
  rfl

/-- No consistency or overlap assumption is needed to represent the fields. -/
theorem SeqBuilder.realizable_iff (q : SeqBuilder) :
    (∃ P, q.Realizes P) ↔ q.IsOrder := by
  constructor
  · rintro ⟨P, h⟩
    constructor
    · rw [← h.dep]; exact dep_irrefl P
    · rw [← h.dep]; exact dep_trans P
    · rw [← h.dep, ← h.events]; exact dep_support P
  · exact fun h => ⟨q.realize h, SeqBuilder.realize_spec q h⟩

theorem SeqBuilder.realize_seq_iff (q : SeqBuilder) (h : q.IsOrder)
    (a : q.left.WF) (b : q.right.WF) :
    Seq (q.realize h) q.left q.right ↔ q.Compatible := by
  rw [SeqBuilder.realize, buildSeq_iff a b]
  exact ⟨fun ⟨x, y, z⟩ => ⟨x, y, z⟩, fun h => ⟨h.agree, h.left, h.right⟩⟩

/-! ## Completeness of the builder for relational sequencing -/

/-- Rebuild any sequential result from the same order. The result list
may enumerate the union differently and the logical fields may differ
syntactically, so recovery here uses name-preserving equivalence. -/
theorem SeqBuilder.rebuild (q : SeqBuilder) {P : Model} (dep : q.dep = P.dep)
    (s : Seq P q.left q.right) :
    q.Compatible ∧ ∃ h : q.IsOrder, P.Equivalent (q.realize h) := by
  have es (e : Event) : e ∈ P.events ↔ e ∈ q.events :=
    (s.union.events e).trans List.mem_append.symm
  have h : q.IsOrder := by
    constructor
    · rw [dep]; exact dep_irrefl P
    · rw [dep]; exact dep_trans P
    · intro d e r
      obtain ⟨hd, he⟩ := dep_support P (dep ▸ r)
      exact ⟨(es d).mp hd, (es e).mp he⟩
  have fields := SeqBuilder.realize_spec q h
  have lab : P.label = q.label := by
    funext e
    unfold SeqBuilder.label seqLabel
    split
    · exact s.labels.left _ ‹_›
    · by_cases hb : e ∈ q.right.events
      · exact s.labels.right _ hb
      · have hp : e ∉ P.events := by simp [s.union.events, *]
        rw [label_outside P e hp, label_outside q.right e hb]
  refine ⟨?_, h, es, ?_, ?_, s.transform, s.termination, ?_⟩
  · refine ⟨fun e ha hb => (s.labels.left e ha).symm.trans (s.labels.right e hb), ?_, ?_⟩
    · rw [dep]; exact (projects_left s.union s.labels).order
    · rw [dep]; exact (projects_right s.union s.labels).order
  · rw [fields.label, lab]; exact fun _ => rfl
  · rw [fields.pre, SeqBuilder.pre, dep, ← lab]; exact s.pre
  · rw [fields.dep, dep]; exact fun _ _ => Iff.rfl

/-- Exact membership at the given result, allowing shared names and
arbitrary enumerations of the same support. -/
theorem denotes_seq_iff_builder (α : ThreadId) (s t : Stmt) (P : Model) :
    Denotes α (.seq s t) P ↔ ∃ (q : SeqBuilder) (h : q.IsOrder),
      Denotes α s q.left ∧ Denotes α t q.right ∧ q.Compatible ∧ P.Equivalent (q.realize h) := by
  constructor
  · intro h
    cases h with
    | @seq _ A B _ _ a b ab =>
      let q : SeqBuilder := ⟨A, B, P.dep⟩
      obtain ⟨ok, order, same⟩ := SeqBuilder.rebuild q rfl ab
      exact ⟨q, order, a, b, ok, same⟩
  · rintro ⟨q, order, a, b, ok, same⟩
    have h := (SeqBuilder.realize_seq_iff q order (denotes_wf a) (denotes_wf b)).mpr ok
    exact .seq a b ((seq_more same (equivalent_refl _) (equivalent_refl _)).mpr h)

end Silmaril.Proofs.Semantics.PwT
