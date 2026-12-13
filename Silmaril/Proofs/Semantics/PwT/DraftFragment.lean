module

public import Silmaril.Semantics.PwT.DraftFragment.Defs
public import Silmaril.Semantics.PwT.DraftInit.Thms

public section

namespace Silmaril.Proofs.Semantics.PwT
open Silmaril.Semantics Silmaril.Semantics.PwT

variable {a : DraftRead} {α : ThreadId} {P A B : Model} {r s : Reg} {x y z : Loc} {i : Value}

/-! ## Relaxed leaf witnesses -/

theorem DraftRead.initWrite_stores (a : DraftRead) (α : ThreadId) (h : Event) (i : Value)
    (hi : i ∈ a.values) : a.Stores α a.x i (a.initWrite α h i) := by
  obtain ⟨es, label, pre, tr, term⟩ := a.initWrite_spec α h i
  refine ⟨hi, (a.initWrite_complete α h i hi).laws, fun _ => i, fun _ => .tt,
    fun _ _ => hi, ?_, ?_, ?_, fun D p w _ => tr D p w, fun w _ => term w, fun _ _ => rfl⟩
  · simp [es]
  · simpa only [es, List.mem_singleton, forall_eq] using label
  · intro e he w _
    rw [List.mem_singleton.mp he]
    exact pre w

/-- R3 and R4 when Q is false. Even with no active guard the
fallback tests a nonempty value domain. X2 is unnecessary. -/
theorem DraftRead.Clauses.no_q (rd : a.Clauses α A) {w : World} (dom : a.InDomain w) (off : ¬ w.q a.x) :
    (∀ e, ¬ (A.pre e).Holds w) ∧ (∀ D, ¬ (A.transform D .ff).Holds w) := by
  have no (e : Event) : ¬ (A.pre e).Holds w := by
    by_cases he : e ∈ A.events
    · rw [rd.pre e he w dom, DraftRead.pre, ite_eq_left ((rd.events e).mp he), holds_conj]
      exact fun h => off h.2
    · rw [rd.outside e he]
      exact holds_ff w
  refine ⟨no, fun D h => ?_⟩
  obtain ⟨cases, fallback⟩ := (rd.holds_transform D .ff dom).mp h
  by_cases active : a.Active w
  · obtain ⟨e, he, g⟩ := active
    exact holds_ff _ (cases e ((rd.events e).mpr he) g (fun k => (no e k).elim))
  · exact holds_ff _ (fallback active 0 a.zero)

private theorem read_label (rd : a.Reads α r x A) {e : Event} (he : e ∈ A.events) :
    ∃ v, A.label e = ⟨.load false .relaxed x v, α⟩ := by
  obtain ⟨b, _, _, rfl, mode, h⟩ := rd
  exact ⟨b.value e, by rw [h.label e he, mode]⟩

/-- At an event absent from the suffix, the result precondition
entails Qx for every possible first READ witness. -/
theorem DraftRead.SeqOn.read_only_pre (seq : a.SeqOn P A B) (rd : a.Reads α r x A)
    {e : Event} (he : e ∈ P.events) (no : e ∉ B.events) {w : World} (dom : a.InDomain w) :
    (P.pre e).Holds w → w.q x := by
  obtain ⟨b, same, _, rfl, _, h⟩ := rd
  have dv : b.InDomain w := by simpa only [DraftRead.InDomain, same] using dom
  intro pre
  by_contra off
  obtain ⟨np, nt⟩ := DraftRead.Clauses.no_q h.toClauses dv off
  rw [seq.pre e he w dom, DraftRead.seqCondition, seq.right.outside e no, holds_disj] at pre
  exact pre.elim (np e) (nt _)

/-! ## Observable restriction on every right-associated result -/

/-- For distinct read locations the final load labels determine
exactly the names in the first leaf, disjoint from the suffix.
The store may be at either read location. -/
theorem DraftRead.SeqOn.first_read_names (seq : a.SeqOn P A B) (rd : a.Reads α r x A)
    (suffix : DraftRead.seqSet a.SeqOn (a.Reads α s y) (a.Stores α z i) B) (ne : x ≠ y) (e : Event) :
    (e ∈ A.events ↔ e ∈ P.events ∧ ∃ v, P.label e = ⟨.load false .relaxed x v, α⟩) ∧
      (e ∈ A.events → e ∉ B.events) := by
  obtain ⟨M, N, mid, store, bc⟩ := suffix
  have absent (v : Value) (label : P.label e = ⟨.load false .relaxed x v, α⟩) : e ∉ B.events := by
    intro he
    rw [seq.labels.right e he] at label
    rcases (bc.union.events e).mp he with hm | hn
    · obtain ⟨u, load⟩ := read_label mid hm
      rw [bc.labels.left e hm, load] at label
      cases label
      exact ne rfl
    · obtain ⟨_, _, _, _, _, _, lbl, _⟩ := store
      rw [bc.labels.right e hn, lbl e hn] at label
      cases label
  have first (he : e ∈ A.events) : ∃ v, P.label e = ⟨.load false .relaxed x v, α⟩ := by
    rw [seq.labels.left e he]
    exact read_label rd he
  refine ⟨⟨fun he => ⟨(seq.union.events e).mpr (.inl he), first he⟩, ?_⟩, ?_⟩
  · rintro ⟨he, v, label⟩
    exact ((seq.union.events e).mp he).resolve_right (absent v label)
  · intro he
    obtain ⟨v, label⟩ := first he
    exact absent v label

/-- This test uses only the proposed result. It quantifies over all
leaf models and intermediate witnesses, without assuming completeness. -/
theorem DraftRead.read_read_store_pre (ne : x ≠ y)
    (right : DraftRead.seqSet a.SeqOn (a.Reads α r x)
      (DraftRead.seqSet a.SeqOn (a.Reads α s y) (a.Stores α z i)) P)
    {e : Event} {v : Value} (he : e ∈ P.events) (label : P.label e = ⟨.load false .relaxed x v, α⟩)
    {w : World} (dom : a.InDomain w) : (P.pre e).Holds w → w.q x := by
  obtain ⟨A, B, rd, suffix, seq⟩ := right
  obtain ⟨names, no⟩ := DraftRead.SeqOn.first_read_names seq rd suffix ne e
  exact DraftRead.SeqOn.read_only_pre seq rd he (no (names.mpr ⟨he, v, label⟩)) dom

/-- A total left-associated witness violating the observable test
separates both choices of binary semantics. The leaves range over
the same relaxed statement sets on each side. -/
theorem DraftRead.read_read_store_separates (ne : x ≠ y)
    (left : DraftRead.seqSet a.SeqTotal
      (DraftRead.seqSet a.SeqTotal (a.Reads α r x) (a.Reads α s y)) (a.Stores α z i) P)
    {e : Event} {v : Value} (he : e ∈ P.events) (label : P.label e = ⟨.load false .relaxed x v, α⟩)
    {w : World} (dom : a.InDomain w) (pre : (P.pre e).Holds w) (off : ¬ w.q x) :
    ∀ seq ∈ [a.SeqOn, a.SeqTotal],
      DraftRead.seqSet seq (DraftRead.seqSet seq (a.Reads α r x) (a.Reads α s y)) (a.Stores α z i) P ∧
        ¬ DraftRead.seqSet seq (a.Reads α r x) (DraftRead.seqSet seq (a.Reads α s y) (a.Stores α z i)) P := by
  have no : ¬ DraftRead.seqSet a.SeqOn (a.Reads α r x)
      (DraftRead.seqSet a.SeqOn (a.Reads α s y) (a.Stores α z i)) P :=
    fun right => off (DraftRead.read_read_store_pre ne right he label dom pre)
  intro seq h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · obtain ⟨AB, C, ⟨A, B, ha, hb, ab⟩, hc, l⟩ := left
    exact ⟨⟨AB, C, ⟨A, B, ha, hb, ab.1⟩, hc, l.1⟩, no⟩
  · refine ⟨left, ?_⟩
    rintro ⟨A, BC, ha, ⟨B, C, hb, hc, bc⟩, r⟩
    exact no ⟨A, BC, ha, ⟨B, C, hb, hc, bc.1⟩, r.1⟩

end Silmaril.Proofs.Semantics.PwT
