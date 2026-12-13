module

public import Silmaril.Semantics.PwT.DraftInit.Defs
public import Silmaril.Semantics.PwT.DraftReadResult.Thms
public import Silmaril.Semantics.PwT.Sequence.Thms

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

theorem DraftRead.InitSeq.holds_transform (s : a.InitSeq α h i B P)
    (D : EventSet) (p : Formula) {w : World} (dom : a.InDomain w) :
    (P.transform D p).Holds w ↔ (B.transform D p).Holds (afterInit w a.x i) := by
  rw [s.transform D p w dom, seqFamily, Function.comp_apply, DraftRead.initWrite_eval]

/-- Even acquire and SC terminate here. Coverage persists after the
write and Qx is true, so κ(E) holds in the updated world. -/
theorem DraftRead.InitSeq.terminates (s : a.InitSeq α h i B P) {w : World} (dom : a.InDomain w) :
    P.termination.Holds w := by
  have next := DraftRead.afterInit_inDomain s.inRange dom
  rw [s.termination w dom, seqTerm, holds_conj, DraftRead.initWrite_eval,
    s.read.termination _ next, DraftRead.holds_termination]
  exact ⟨holds_tt w, .inr ⟨s.read.toClauses.result_iff.mp s.read _ next,
    by simp [afterInit, World.setQ, World.setLoc]⟩⟩

/-- Transport the finite laws through the domain-preserving literal
update. X2 comes from the right operand's Result. -/
theorem DraftRead.InitSeq.lawsOn (s : a.InitSeq α h i B P) : a.LawsOn P := by
  have law := DraftRead.Result.lawsOn s.read
  refine ⟨s.outside, ?_, ?_, ?_, ?_, ?_⟩
  · intro D p q w dom
    simp only [holds_conj, DraftRead.InitSeq.holds_transform s _ _ dom,
      law.conj D p q _ (DraftRead.afterInit_inDomain s.inRange dom)]
  · intro D p q w dom
    simp only [holds_disj, DraftRead.InitSeq.holds_transform s _ _ dom,
      law.disj D p q _ (DraftRead.afterInit_inDomain s.inRange dom)]
  · intro D p q ent w dom
    simp only [DraftRead.InitSeq.holds_transform s _ _ dom]
    exact law.mono D ent _ (DraftRead.afterInit_inDomain s.inRange dom)
  · intro C D sub p w dom
    simp only [DraftRead.InitSeq.holds_transform s _ _ dom]
    exact law.index C D (fun e hc he => sub e hc ((s.union.events e).mpr (.inr he)))
      p _ (DraftRead.afterInit_inDomain s.inRange dom)
  · intro w dom _
    rw [DraftRead.InitSeq.holds_transform s _ _ dom]
    exact s.read.toClauses.transform_true _ (DraftRead.afterInit_inDomain s.inRange dom)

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
  have right (d : Event) (hd : d ∈ B.events) (e : Event) (he : e ∈ B.events) :
      M.dep d e ↔ edge d e := by
    simp only [M, buildSeq_dep, List.mem_append, hd, he, or_true, true_and]
  constructor
  · intro s
    exact ⟨DraftRead.InitSeq.fresh s, fun d hd e he =>
      (right d hd e he).symm.trans ((projects_right s.union s.labels).order d hd e he)⟩
  · rintro ⟨fresh, restrict⟩
    have u : Union M A B := by
      refine ⟨fun _ => List.mem_append, ?_, ?_⟩
      · intro d e
        have no (dep : A.dep d e) : False := by
          obtain ⟨hd, he⟩ := dep_support A dep
          rw [List.mem_singleton.mp hd, List.mem_singleton.mp he] at dep
          exact dep_irrefl A h dep
        refine ⟨?_, fun dep => (no dep).elim⟩
        rintro ⟨hd, he, de⟩
        rw [List.mem_singleton.mp hd, List.mem_singleton.mp he] at de
        exact (dep_irrefl M h de).elim
      · intro d e
        constructor
        · rintro ⟨hd, he, de⟩
          exact (restrict d hd e he).mp ((right d hd e he).mp de)
        · intro de
          obtain ⟨hd, he⟩ := dep_support B de
          exact ⟨hd, he, (right d hd e he).mpr ((restrict d hd e he).mpr de)⟩
    have labels : LabelUnion M A B := buildSeq_labels edge irr trans
      (fun e he mem => (fresh (List.mem_singleton.mp he ▸ mem)).elim)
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
