module

public import Silmaril.Semantics.PwT.DraftInit.Defs
public import Silmaril.Semantics.PwT.DraftReadResult.Thms
public import Silmaril.Semantics.PwT.DraftSequence.Thms

public section

namespace Silmaril.Proofs.Semantics.PwT
open Silmaril.Semantics Silmaril.Semantics.PwT

variable {a : DraftRead} {α : ThreadId} {B P : Model} {h : Event} {i : Value}

/-! ## W1–W6 and domain preservation -/

theorem DraftRead.afterInit_inDomain (hi : i ∈ a.values) {w : World} (dom : a.InDomain w) :
    a.InDomain (afterInit w a.x i) := by
  refine ⟨?_, dom.2⟩
  intro y
  by_cases eq : a.x = y <;> simp [afterInit, World.setLoc, World.setQ, eq, hi, dom.1]

private theorem init_pre (e : Event) :
    (a.initWrite α h i).pre e = if e = h then .tt else .ff := by
  simp [DraftRead.initWrite, DraftRead.withOutside, literalWrites, Model.ofNamed]

private theorem init_label : (a.initWrite α h i).label h = ⟨.store .plain .relaxed a.x i, α⟩ := by
  change (literalWrites [h] α a.x i).label h = _
  simp [literalWrites, ofNamed_label]

theorem DraftRead.initWrite_eval (a : DraftRead) (α : ThreadId) (h : Event) (i : Value)
    (D : EventSet) (p : Formula) (w : World) :
    ((a.initWrite α h i).transform D p).Holds w ↔ p.Holds (afterInit w a.x i) := by
  change (writePT a.x (.val i) .tt p).Holds w ↔ _
  simp [writePT, Formula.Holds, afterInit, Expr.eval, Formula.tt, Formula.eval]

/-- W1 follows from singleton support. The W3 witness tt has no event
registers (W6). W4 and W5 use the disjunction of actual preconditions. -/
theorem DraftRead.initWrite_spec (a : DraftRead) (α : ThreadId) (h : Event) (i : Value) :
    (a.initWrite α h i).events = [h] ∧
    (a.initWrite α h i).label h = ⟨.store .plain .relaxed a.x i, α⟩ ∧
    ((a.initWrite α h i).pre h).Equiv (Formula.tt.conj (.eqEE (.val i) (.val i))) ∧
    (∀ D p, ((a.initWrite α h i).transform D p).Equiv
      (writePT a.x (.val i) (a.initWrite α h i).enabled p)) ∧
    (a.initWrite α h i).termination.Equiv (a.initWrite α h i).enabled := by
  have en (w : World) : (a.initWrite α h i).enabled.eval w = true := by
    change (Formula.disjList [((a.initWrite α h i).pre h)]).Holds w
    simp [init_pre]
  refine ⟨rfl, init_label, ?_, ?_, ?_⟩
  · intro w
    rw [init_pre, holds_conj]
    simp [Formula.Holds, Formula.eval, Expr.eval]
  · intro D p w
    rw [DraftRead.initWrite_eval]
    simp [writePT, Formula.Holds, afterInit, Expr.eval, en]
  · exact fun w => iff_of_true (holds_tt w) (en w)

theorem DraftRead.initWrite_complete (a : DraftRead) (α : ThreadId) (h : Event) (i : Value)
    (hi : i ∈ a.values) : a.CompleteOn (a.initWrite α h i) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, fun w _ => holds_tt w⟩
  · exact fun _ he => ite_eq_right he
  · intro D p q w _; simp only [DraftRead.initWrite_eval, holds_conj]
  · intro D p q w _; simp only [DraftRead.initWrite_eval, holds_disj]
  · intro D p q ent w dom
    simp only [DraftRead.initWrite_eval]
    exact ent _ (DraftRead.afterInit_inDomain hi dom)
  · exact fun _ _ _ _ _ _ test => test
  · intro w _ _; simp only [DraftRead.initWrite_eval, holds_tt]
  · intro e he w _
    change e ∈ [h] at he
    simp [init_pre, List.mem_singleton.mp he]

theorem DraftRead.Result.lawsOn (rd : a.Result α B) : a.LawsOn B :=
  ⟨rd.outside, rd.toClauses.conj, rd.disj, fun D _ _ ent _ dom => rd.toClauses.mono D ent dom,
    fun C D sub p _ dom => rd.toClauses.index_mono C D sub p dom,
    fun _ dom _ => rd.toClauses.transform_true _ dom⟩

/-! ## S3, S4 and S5 at initialized worlds -/

/-- S2 rules out overlap between the store and any load. -/
theorem DraftRead.InitSeq.fresh (s : a.InitSeq α h i B P) : h ∉ B.events := by
  intro mem
  have l := s.labels.left h (show h ∈ [h] by simp)
  rw [init_label, s.labels.right h mem, s.read.label h mem] at l
  cases l

theorem DraftRead.InitSeq.holds_pre (s : a.InitSeq α h i B P) (e : Event)
    {w : World} (dom : a.InDomain w) :
    (P.pre e).Holds w ↔ e = h ∨ (e ∈ B.events ∧ (a.guard e).Holds (afterInit w a.x i)) := by
  rw [s.pre e w dom, DraftRead.seqCondition, holds_disj, DraftRead.initWrite_eval, init_pre]
  by_cases he : e = h
  · simp [he]
  by_cases mem : e ∈ B.events
  · rw [s.read.pre e mem _ (DraftRead.afterInit_inDomain s.inRange dom)]
    have q : (Formula.q a.x).Holds (afterInit w a.x i) := by
      simp [Formula.Holds, Formula.eval, afterInit, World.setQ, World.setLoc]
    simp [he, mem, DraftRead.pre, (s.read.events e).mp mem, q]
  · simp [he, mem, s.read.outside e mem]

/-- The literal left transformer preserves false even at the empty
index. Consequently S3 on the carrier implies S3 at every name. -/
theorem DraftRead.initSeq_iff (rd : a.Result α B) (hi : i ∈ a.values) (h : Event) (P : Model) :
    a.InitSeq α h i B P ↔ a.SeqOn P (a.initWrite α h i) B := by
  constructor
  · intro s
    exact ⟨(DraftRead.initWrite_complete a α h i hi).laws, DraftRead.Result.lawsOn rd,
      s.union, s.labels, s.outside, fun e _ => s.pre e, s.transform, s.termination⟩
  · intro s
    refine ⟨hi, rd, s.union, s.labels, s.outside, s.all_names_iff.mpr ?_, s.transform, s.termination⟩
    intro w _
    simp [DraftRead.initWrite_eval]

/-- A literal left operand sets Qx and x before evaluating either
the continuation transformer or its termination. B may be any lawful
right operand. -/
theorem DraftRead.SeqOn.after_literal (s : a.SeqOn P (a.initWrite α h i) B)
    {w : World} (dom : a.InDomain w) :
    (∀ D p, (P.transform D p).Holds w ↔ (B.transform D p).Holds (afterInit w a.x i)) ∧
      (P.termination.Holds w ↔ B.termination.Holds (afterInit w a.x i)) := by
  constructor
  · intro D p
    rw [s.transform D p w dom, seqFamily, Function.comp_apply, DraftRead.initWrite_eval]
  · rw [s.termination w dom, seqTerm, holds_conj, DraftRead.initWrite_eval]
    exact and_iff_right (holds_tt w)

theorem DraftRead.InitSeq.holds_transform (s : a.InitSeq α h i B P)
    (D : EventSet) (p : Formula) {w : World} (dom : a.InDomain w) :
    (P.transform D p).Holds w ↔ (B.transform D p).Holds (afterInit w a.x i) :=
  (DraftRead.SeqOn.after_literal ((DraftRead.initSeq_iff s.read s.inRange h P).mp s) dom).1 D p

/-- Even acquire and SC terminate here. Coverage persists after the
write and Qx is true, so κ(E) holds in the updated world. -/
theorem DraftRead.InitSeq.terminates (s : a.InitSeq α h i B P) {w : World} (dom : a.InDomain w) :
    P.termination.Holds w := by
  have next := DraftRead.afterInit_inDomain s.inRange dom
  rw [(DraftRead.SeqOn.after_literal ((DraftRead.initSeq_iff s.read s.inRange h P).mp s) dom).2,
    s.read.termination _ next, DraftRead.holds_termination]
  exact .inr ⟨s.read.toClauses.result_iff.mp s.read _ next, by simp [afterInit, World.setQ, World.setLoc]⟩

/-- The two operands satisfy the finite-domain laws required by S4 and S5. -/
theorem DraftRead.InitSeq.lawsOn (s : a.InitSeq α h i B P) : a.LawsOn P :=
  ((DraftRead.initSeq_iff s.read s.inRange h P).mp s).lawsOn

/-- Exactly one distinct read name is necessary and sufficient. This
counts occurrences, not list entries, and makes no RF assumption. -/
theorem DraftRead.InitSeq.complete_iff (s : a.InitSeq α h i B P) :
    a.CompleteOn P ↔ ∃! e, e ∈ B.events := by
  have active := s.read.toClauses.result_iff.mp s.read
  constructor
  · intro c
    let w : World := ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => false⟩
    have dom : a.InDomain w := ⟨fun _ => a.zero, fun _ => a.zero, fun _ => a.zero⟩
    have next := DraftRead.afterInit_inDomain s.inRange dom
    obtain ⟨e, he, ge⟩ := active _ next
    refine ⟨e, (s.read.events e).mpr he, ?_⟩
    intro f hf
    have pre := c.pre f ((s.union.events f).mpr (.inr hf)) w dom
    rcases (DraftRead.InitSeq.holds_pre s f dom).mp pre with eq | ⟨_, gf⟩
    · exact (DraftRead.InitSeq.fresh s (eq ▸ hf)).elim
    · exact s.read.exclusive _ next f ((s.read.events f).mp hf) e he gf ge
  · rintro ⟨e, _, unique⟩
    refine ⟨DraftRead.InitSeq.lawsOn s, ?_, fun _ dom => DraftRead.InitSeq.terminates s dom⟩
    intro f hf w dom
    apply (DraftRead.InitSeq.holds_pre s f dom).mpr
    rcases (s.union.events f).mp hf with init | mem
    · exact .inl (List.mem_singleton.mp init)
    obtain ⟨d, hd, gd⟩ := active _ (DraftRead.afterInit_inDomain s.inRange dom)
    have eq := (unique d ((s.read.events d).mpr hd)).trans (unique f mem).symm
    exact .inr ⟨mem, eq ▸ gd⟩

/-- Completeness for a result given through the general sequencing API. -/
theorem DraftRead.SeqOn.init_complete_iff (s : a.SeqOn P (a.initWrite α h i) B)
    (rd : a.Result α B) (hi : i ∈ a.values) :
    a.CompleteOn P ↔ ∃! e, e ∈ B.events :=
  DraftRead.InitSeq.complete_iff ((DraftRead.initSeq_iff rd hi h P).mpr s)

/-! ## Realization by the ordinary builder -/

/-- Exactly S2 and the restriction of the supplied order to the
right operand remain to check. The left order is empty. -/
theorem DraftRead.buildInit_iff (rd : a.Result α B) (hi : i ∈ a.values) (h : Event)
    (edge : Event → Event → Prop) (irr : ∀ e, ¬ edge e e)
    (trans : ∀ {d e f}, edge d e → edge e f → edge d f) :
    a.InitSeq α h i B (a.buildInit α h i B edge irr trans) ↔
      h ∉ B.events ∧ ∀ d ∈ B.events, ∀ e ∈ B.events, edge d e ↔ B.dep d e := by
  let A := a.initWrite α h i
  let M := buildSeq A B edge irr trans
  have shape := DraftRead.shape_iff A B edge irr trans
  constructor
  · intro s
    have compat := shape.mp ⟨⟨s.union.events, s.union.left, s.union.right⟩,
      ⟨s.labels.left, s.labels.right⟩⟩
    exact ⟨DraftRead.InitSeq.fresh s, compat.right⟩
  · rintro ⟨fresh, restrict⟩
    have compat : (SeqBuilder.t A B edge).Compatible := by
      refine ⟨fun e he mem => (fresh (List.mem_singleton.mp he ▸ mem)).elim, ?_, restrict⟩
      intro d hd e he
      rw [List.mem_singleton.mp hd, List.mem_singleton.mp he]
      exact iff_of_false (irr _) (dep_irrefl A _)
    obtain ⟨u, labels⟩ := shape.mpr compat
    change Union M A B at u
    refine ⟨hi, rd, ⟨u.events, u.left, u.right⟩, ⟨labels.left, labels.right⟩,
      fun _ he => ite_eq_right he, ?_, fun _ _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
    intro e w _
    change (if e ∈ M.events then
        seqPre A.events B.events M.label M.dep A.pre B.pre A.transform e else Formula.ff).Holds w ↔
      (DraftRead.seqCondition M A B e).Holds w
    simp only [u.events e, seqPre, DraftRead.seqCondition, holds_disj]
    by_cases left : e ∈ A.events
    · have mem : e ∉ B.events := by rw [List.mem_singleton.mp left]; exact fresh
      have taut : (A.pre e).Holds w := by simp [A, init_pre, List.mem_singleton.mp left]
      simp [left, mem, taut]
    · have off : A.pre e = .ff := ite_eq_right left
      by_cases mem : e ∈ B.events
      · simp [left, mem, off]; rfl
      · simp [left, mem, off, rd.outside e mem, A, DraftRead.initWrite_eval]

/-- The right order alone gives one witness without any cross edge. -/
theorem DraftRead.initSeq_exists (rd : a.Result α B) (hi : i ∈ a.values) (h : Event) :
    (∃ P, a.InitSeq α h i B P) ↔ h ∉ B.events := by
  constructor
  · rintro ⟨P, s⟩
    exact DraftRead.InitSeq.fresh s
  · intro fresh
    exact ⟨_, (DraftRead.buildInit_iff rd hi h B.dep (dep_irrefl B) (dep_trans B)).mpr
      ⟨fresh, fun _ _ _ _ => Iff.rfl⟩⟩

end Silmaril.Proofs.Semantics.PwT
