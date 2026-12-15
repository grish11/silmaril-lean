module

public import Silmaril.Semantics.PwT.MergedReads.Defs
public import Silmaril.Semantics.PwT.StoreSkip.Thms

public section

namespace Silmaril.Proofs.Semantics.PwT
open Silmaril.Semantics Silmaril.Semantics.PwT

/-! ## Two sequential applications of R4 -/

variable {α : ThreadId} {r s : Reg} {x : Loc} {d f : Event} {L : Model}

/-- Coq guard coverage forces the only listed name to be active in every world. -/
theorem read_single {μ : Mode} {v : Event → Value} {g : Event → Formula}
    (rd : Read L α r μ x v g) (one : ∀ e, e ∈ L.events ↔ e = d)
    (D : EventSet) (p : Formula) (w : World) :
    (L.transform D p).Holds w ↔
      ((w.q x → v d = w.ereg d ∨ (¬ D d ∧ w.loc x = w.ereg d)) →
        p.Holds (w.setReg r (w.ereg d))) := by
  obtain ⟨e, ⟨he, hg⟩, _⟩ := read_unique rd w
  have eq := (one e).mp he
  subst e
  exact read_selected rd D p w he hg

theorem TwoReads.denotes (t : TwoReads α r s x d f L) :
    Denotes α (.seq (.read r x .relaxed) (.read s x .relaxed)) L :=
  .seq (.read t.firstRead) (.read t.secondRead) t.seq

theorem TwoReads.names (t : TwoReads α r s x d f L) (e : Event) :
    e ∈ L.events ↔ e = d ∨ e = f := by
  rw [t.seq.union.events, t.left, t.right]

theorem TwoReads.labels (t : TwoReads α r s x d f L) :
    L.label d = ⟨.load false .relaxed x (t.u d), α⟩ ∧
    L.label f = ⟨.load false .relaxed x (t.v f), α⟩ := by
  have hd := (t.left d).mpr rfl
  have hf := (t.right f).mpr rfl
  exact ⟨(t.seq.labels.left d hd).trans (t.firstRead.label d hd),
    (t.seq.labels.right f hf).trans (t.secondRead.label f hf)⟩

theorem TwoReads.shared_value (t : TwoReads α r s x d f L) (shared : d = f) : t.u d = t.v f := by
  subst f
  obtain ⟨hd, hf⟩ := TwoReads.labels t
  simpa using hd.symm.trans hf

/-- S4 keeps D in both factors. Register updates leave Q, x and
both event registers unchanged, even if the names coincide. -/
theorem TwoReads.transform (t : TwoReads α r s x d f L) (D : EventSet) (p : Formula) (w : World) :
    (L.transform D p).Holds w ↔
      ((w.q x → t.u d = w.ereg d ∨ (¬ D d ∧ w.loc x = w.ereg d)) →
       (w.q x → t.v f = w.ereg f ∨ (¬ D f ∧ w.loc x = w.ereg f)) →
        p.Holds ((w.setReg r (w.ereg d)).setReg s (w.ereg f))) := by
  rw [t.seq.transform D p w, seqFamily, Function.comp_apply, read_single t.firstRead t.left,
    read_single t.secondRead t.right]
  rfl

/-- Shared reads have the transformer of a read followed by a copy from r to s,
on all postconditions. This alone does not compare S3 preconditions. -/
theorem TwoReads.shared_transform (t : TwoReads α r s x d f L) (shared : d = f)
    (D : EventSet) (p : Formula) :
    (L.transform D p).Equiv (t.first.transform D (p.substReg s (.reg r))) := by
  subst f
  intro w
  rw [TwoReads.transform t, read_single t.firstRead t.left, ← TwoReads.shared_value t rfl]
  simp [Formula.Holds, Expr.eval, World.setReg]

private theorem eq_at (t : TwoReads α r s x d f L) (regs : r ≠ s) (D : EventSet) (w : World) :
    (L.transform D (.eqEE (.reg r) (.reg s))).Holds w ↔
      ((w.q x → t.u d = w.ereg d ∨ (¬ D d ∧ w.loc x = w.ereg d)) →
       (w.q x → t.v f = w.ereg f ∨ (¬ D f ∧ w.loc x = w.ereg f)) →
        w.ereg d = w.ereg f) := by
  rw [TwoReads.transform t]
  simp [Formula.Holds, Formula.eval, Expr.eval, World.setReg, Ne.symm regs]

/-- Label consistency sees only the two recorded values. It cannot
decide whether an edge is needed for completeness. -/
theorem TwoReads.consistent_iff (t : TwoReads α r s x d f L) (regs : r ≠ s) (D : EventSet) :
    L.Consistent (L.transform D (.eqEE (.reg r) (.reg s))) ↔ t.u d = t.v f := by
  obtain ⟨hd, hf⟩ := TwoReads.labels t
  have agree (w : World) (a : L.Agrees w) :
      (L.transform D (.eqEE (.reg r) (.reg s))).Holds w ↔ t.u d = t.v f := by
    have left := a d (t.u d) ((mem_theta L d _).mpr
      ⟨(TwoReads.names t d).mpr (.inl rfl), false, .relaxed, x, congrArg Action.label hd⟩)
    have right := a f (t.v f) ((mem_theta L f _).mpr
      ⟨(TwoReads.names t f).mpr (.inr rfl), false, .relaxed, x, congrArg Action.label hf⟩)
    simp [eq_at t regs, left, right]
  rw [Silmaril.Semantics.PwT.consistent_iff]
  constructor
  · rintro ⟨w, a, h⟩; exact (agree w a).mp h
  · intro same
    obtain ⟨w, a, _⟩ := (Silmaril.Semantics.PwT.consistent_iff L _).mp (q_lconsistent L x)
    exact ⟨w, a, (agree w a).mpr same⟩

/-- Universal initialized valuations range over free event registers.
Distinct names can vary independently. Both must be indexed when the
matching label value differs from the initializer. -/
theorem TwoReads.eq_afterInit_iff (t : TwoReads α r s x d f L) (regs : r ≠ s) (i : Value)
    (D : EventSet) :
    (∀ w, (L.transform D (.eqEE (.reg r) (.reg s))).Holds (afterInit w x i)) ↔
      t.u d = t.v f ∧ (d = f ∨ i = t.u d ∨ (D d ∧ D f)) := by
  have atWorld (w : World) : (L.transform D (.eqEE (.reg r) (.reg s))).Holds (afterInit w x i) ↔
      (t.u d = w.ereg d ∨ (¬ D d ∧ i = w.ereg d) →
       t.v f = w.ereg f ∨ (¬ D f ∧ i = w.ereg f) → w.ereg d = w.ereg f) := by
    rw [eq_at t regs]
    simp [afterInit, World.setQ, World.setLoc]
  constructor
  · intro h
    by_cases same : d = f
    · exact ⟨TwoReads.shared_value t same, .inl same⟩
    have compare (a b : Value) (ha : t.u d = a ∨ (¬ D d ∧ i = a))
        (hb : t.v f = b ∨ (¬ D f ∧ i = b)) : a = b := by
      let w : World := ⟨fun _ => 0, fun _ => 0, fun e => if d = e then a else b, fun _ => false⟩
      have both := (atWorld w).mp (h w)
      simp only [w, ↓reduceIte, same] at both
      exact both ha hb
    have matchVal := compare _ _ (.inl rfl) (.inl rfl)
    refine ⟨matchVal, .inr ?_⟩
    by_cases left : D d
    · by_cases right : D f
      · exact .inr ⟨left, right⟩
      · exact .inl (compare _ _ (.inl rfl) (.inr ⟨right, rfl⟩)).symm
    · exact .inl ((compare _ _ (.inr ⟨left, rfl⟩) (.inl rfl)).trans matchVal.symm)
  · rintro ⟨same, cases⟩ w
    apply (atWorld w).mpr
    grind

/-! ## Membership and completeness after initialization -/

private theorem init_eval {I : Model} {i : Value} {v : Event → Value}
    (wr : Write I α x (.val i) .relaxed v) (full : I.Complete)
    (D : EventSet) (p : Formula) (w : World) :
    (I.transform D p).Holds w ↔ p.Holds (afterInit w x i) := by
  have enabled := (wr.termination w).mp (full.term w)
  rw [wr.transform D p w]
  unfold Formula.Holds at enabled ⊢
  simp [writePT, enabled, afterInit, Expr.eval]

/-- With weakest R3 the initialized prefix is a complete statement
denotation. S3 transforms the right read at full left support. -/
theorem TwoReads.initialized (t : TwoReads α r s x d f L) {I H : Model} {i : Value} {v : Event → Value}
    (wr : Write I α x (.val i) .relaxed v) (full : I.Complete) (seq : Seq H I L)
    (left : (t.first.pre d).Equiv (.q x)) (right : (t.second.pre f).Equiv (.q x)) :
    Denotes α (.seq (.write x .relaxed (.val i)) (.seq (.read r x .relaxed) (.read s x .relaxed))) H ∧
      H.Complete := by
  have readPre (e : Event) (he : e ∈ L.events) (w : World) :
      (L.pre e).Holds (afterInit w x i) := by
    rw [t.seq.pre e]
    by_cases hf : e ∈ t.second.events
    · have eq := (t.right e).mp hf
      subst e
      simp only [seqPre, hf, ↓reduceIte, holds_disj]
      right
      rw [read_single t.firstRead t.left]
      intro _
      rw [right]
      simp [Formula.Holds, Formula.eval, World.setReg, afterInit, World.setQ, World.setLoc]
    · have hd := ((t.seq.union.events e).mp he).resolve_right hf
      have eq := (t.left e).mp hd
      subst e
      simp only [seqPre, hf, hd, ↓reduceIte, left _]
      simp [Formula.Holds, Formula.eval, afterInit, World.setQ, World.setLoc]
  refine ⟨.seq (.write wr) (TwoReads.denotes t) seq, seq.wf, ?_, ?_⟩
  · intro e he w
    rw [seq.pre e w]
    by_cases h : e ∈ L.events
    · simp only [seqPre, h, ↓reduceIte, holds_disj]
      exact .inr ((init_eval wr full _ _ w).mpr (readPre e h w))
    · have hi := ((seq.union.events e).mp he).resolve_right h
      simpa [seqPre, hi, h] using full.pre e hi w
  · intro w
    rw [seq.termination w, seqTerm, holds_conj, init_eval wr full, t.seq.termination,
      seqTerm, holds_conj, read_single t.firstRead t.left]
    exact ⟨full.term w, read_terminates t.firstRead _, fun _ => read_terminates t.secondRead _⟩

private theorem prefix_transform {I H : Model} {i : Value} {v : Event → Value}
    (wr : Write I α x (.val i) .relaxed v) (full : I.Complete) (seq : Seq H I L)
    (D : EventSet) (p : Formula) (w : World) :
    (H.transform D p).Holds w ↔ (L.transform D p).Holds (afterInit w x i) := by
  rw [seq.transform D p w, seqFamily, Function.comp_apply, init_eval wr full]

private theorem store_at (t : TwoReads α r s x d f L)
    {I H T P : Model} {i v : Value} {u : Event → Value} {y : Loc} {e : Event}
    (locs : x ≠ y) (wr : Write I α x (.val i) .relaxed u) (init : I.Complete)
    (seq : Seq H I L) (out : Seq P H T) (he : e ∈ T.events)
    (lab : P.label e = ⟨.store .plain .relaxed y v, α⟩) (w : World) :
    (P.pre e).Holds w ↔ (L.transform (fun a => P.dep a e) (T.pre e)).Holds (afterInit w x i) := by
  have fresh : e ∉ H.events := by
    intro h
    rw [out.labels.left e h] at lab
    rcases (seq.union.events e).mp h with hi | hl
    · simp [seq.labels.left e hi, wr.label e hi, locs] at lab
    rw [seq.labels.right e hl] at lab
    rcases (TwoReads.names t e).mp hl with eq | eq
    · simp [eq, (TwoReads.labels t).1] at lab
    · simp [eq, (TwoReads.labels t).2] at lab
  rw [out.pre e w]
  simp [seqPre, fresh, he, lab, Action.isRead]
  exact prefix_transform wr init seq _ _ w

/-- Necessity for any then arm with such a store, even with stronger
preconditions. The prefix itself need not be assumed complete. -/
theorem TwoReads.store_required (t : TwoReads α r s x d f L) (regs : r ≠ s)
    {I H T A B P : Model} {i k : Value} {v : Event → Value} {y : Loc} {e : Event}
    (locs : x ≠ y) (wr : Write I α x (.val i) .relaxed v) (init : I.Complete)
    (seq : Seq H I L) (br : Branch T A B (.eqEE (.reg r) (.reg s))) (sk : Skip B)
    (out : Seq P H T) (full : P.Complete) (he : e ∈ A.events)
    (label : A.label e = ⟨.store .plain .relaxed y k, α⟩) :
    t.u d = t.v f ∧ (d = f ∨ i = t.u d ∨ (P.dep d e ∧ P.dep f e)) := by
  obtain ⟨mem, pre, _⟩ := Branch.skip_right br sk
  have ht := (mem e).mpr he
  have lab := (out.labels.right e ht).trans ((br.labels.left e he).trans label)
  have entails : (T.pre e).Entails (.eqEE (.reg r) (.reg s)) :=
    fun w p => ((holds_conj w _ _).mp ((pre e he w).mp p)).1
  apply (TwoReads.eq_afterInit_iff t regs i (fun a => P.dep a e)).mp
  intro w
  exact (t.seq.wf.family.pt _).mono entails _ ((store_at t locs wr init seq out ht lab w).mp
    (full.pre e ((out.union.events e).mpr (.inr ht)) w))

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
      else t.u d ≠ t.v f := by
  obtain ⟨mem, pre, term⟩ := Branch.skip_right br sk
  have hd : H.support d := (seq.union.events d).mpr (.inr ((TwoReads.names t d).mpr (.inl rfl)))
  have hf : H.support f := (seq.union.events f).mpr (.inr ((TwoReads.names t f).mpr (.inr rfl)))
  have termination (w : World) : P.termination.Holds w ↔ (t.u d = w.ereg d → t.v f = w.ereg f →
      w.ereg d = w.ereg f → present = true) := by
    rw [out.termination w, seqTerm, holds_conj, prefix_transform wr init seq,
      TwoReads.transform t, term]
    simp only [full.term w, true_and, hd, hf, not_true_eq_false, false_and, or_false]
    cases present <;> simp [optionalLiteral, literalWrites, Model.ofNamed, Formula.Holds,
      Formula.eval, Formula.tt, Expr.eval, World.setReg, Ne.symm regs, afterInit, World.setLoc, World.setQ]
  have keep (a : Event) (ha : a ∈ H.events) (w : World) : (P.pre a).Holds w := by
    rw [out.pre a w]
    by_cases h : a ∈ T.events <;> simp [seqPre, ha, h, full.pre a ha w]
  cases present
  · have absent (a : Event) : a ∉ T.events := fun ha => List.not_mem_nil ((mem a).mp ha)
    constructor
    · intro complete eq
      let w : World := ⟨fun _ => 0, fun _ => 0, fun _ => t.u d, fun _ => false⟩
      have impossible := (termination w).mp (complete.term w) rfl eq.symm rfl
      cases impossible
    · intro ne
      refine ⟨out.wf, fun a ha => keep a (((out.union.events a).mp ha).resolve_right (absent a)), ?_⟩
      exact fun w => (termination w).mpr (fun u v eq => (ne (u.trans (eq.trans v.symm))).elim)
  · have he := (mem e).mpr List.mem_cons_self
    have lab : P.label e = ⟨.store .plain .relaxed y k, α⟩ :=
      (out.labels.right e he).trans ((br.labels.left e List.mem_cons_self).trans
        ((optionalLiteral_write _ _ _ _ true).label e List.mem_cons_self))
    have guard : (T.pre e).Equiv (.eqEE (.reg r) (.reg s)) := by
      intro w
      rw [pre e List.mem_cons_self w, holds_conj]
      change _ ∧ Formula.tt.Holds w ↔ _
      simp
    have test (w : World) : (P.pre e).Holds w ↔
        (L.transform (fun a => P.dep a e) (.eqEE (.reg r) (.reg s))).Holds (afterInit w x i) := by
      rw [store_at t locs wr init seq out he lab w, pt_respects (t.seq.wf.family.pt _) guard]
    simp only [↓reduceIte]
    constructor
    · intro h
      exact TwoReads.store_required t regs locs wr init seq br sk out h List.mem_cons_self
        ((optionalLiteral_write _ _ _ _ true).label e List.mem_cons_self)
    · intro ok
      have all := (TwoReads.eq_afterInit_iff t regs i (fun a => P.dep a e)).mpr ok
      refine ⟨out.wf, ?_, fun w => (termination w).mpr (fun _ _ _ => rfl)⟩
      intro a ha w
      rcases (out.union.events a).mp ha with hi | hs
      · exact keep a hi w
      have eq : a = e := List.mem_singleton.mp ((mem a).mp hs)
      subst a
      exact (test w).mpr (all w)

/-- With a single shared name the same initialized result can sequence
the then arm directly. This compares the entire relation, including S4
at every index. The else arm must be skip. -/
theorem TwoReads.shared_then (t : TwoReads α r s x d d L)
    {I H T A B P : Model} {i : Value} {v : Event → Value}
    (wr : Write I α x (.val i) .relaxed v) (init : I.Complete) (seq : Seq H I L)
    (br : Branch T A B (.eqEE (.reg r) (.reg s))) (sk : Skip B) (out : Seq P H T) :
    Seq P H A := by
  let g := Formula.eqEE (.reg r) (.reg s)
  obtain ⟨mem, pre, term⟩ := Branch.skip_right br sk
  have lift (D : EventSet) (p q : Formula) (same : ∀ w, g.Holds w → (p.Holds w ↔ q.Holds w)) :
      (H.transform D p).Equiv (H.transform D q) := by
    intro w
    rw [prefix_transform wr init seq, prefix_transform wr init seq, TwoReads.transform t, TwoReads.transform t]
    let a := afterInit w x i
    have hit : g.Holds ((a.setReg r (a.ereg d)).setReg s (a.ereg d)) := by
      simp [g, Formula.Holds, Formula.eval, Expr.eval, World.setReg]
    rw [same _ hit]
  have sub := projects_trans (projects_right out.union out.labels) (projects_left br.union br.labels)
  refine ⟨⟨fun e => by rw [out.union.events, mem], out.union.left, ?_⟩,
    ⟨out.labels.left, sub.label⟩, ?_, ?_, ?_, out.wf, out.wfLeft⟩
  · intro a b
    constructor
    · rintro ⟨ha, hb, dep⟩; exact (sub.order a ha b hb).mp dep
    · intro dep
      obtain ⟨ha, hb⟩ := dep_support A dep
      exact ⟨ha, hb, (sub.order a ha b hb).mpr dep⟩
  · intro e w
    rw [out.pre e w]
    by_cases he : e ∈ A.events
    · have same (D : EventSet) := lift D (T.pre e) (A.pre e) (by
        intro z hz; simp [pre e he z, show (Formula.eqEE (.reg r) (.reg s)).Holds z from hz])
      simp [seqPre, mem, he, same _ w]
    · simp [seqPre, mem, he]
  · intro D p w
    rw [out.transform D p w]
    exact lift D _ _ (by
      intro z hz; simp [br.transform D p z, choose, show (Formula.eqEE (.reg r) (.reg s)).Holds z from hz]) w
  · intro w
    have same := lift H.support T.termination A.termination (by
      intro z hz; simp [term z, show (Formula.eqEE (.reg r) (.reg s)).Holds z from hz])
    simp [out.termination w, seqTerm, same w]

/-! ## Redundant read elimination -/

/-- Restricted §9.1 inclusion for the same result model. The first read
has one name and weakest R3. The second read can reuse its label. -/
theorem redundant_read_single {A B : Model} {u : Event → Value} {g : Event → Formula}
    (rd : Read A α r .relaxed x u g) (one : ∀ e, e ∈ A.events ↔ e = d)
    (weak : (A.pre d).Equiv (.q x)) (assign : Assign B s (.reg r)) (out : Seq L A B) :
    Denotes α (.seq (.read r x .relaxed) (.read s x .relaxed)) L := by
  let C := readAlternatives [d] α s .relaxed x u (fun _ => .tt)
  have second : Read C α s .relaxed x u (fun _ => .tt) := by
    apply (readAlternatives_iff _ _ _ _ _ _ _).mpr
    simp [Exclusive, Formula.Tautology, Formula.tt, Formula.usedERegs, Formula.usedExprs]
  have mem (e : Event) : e ∈ C.events ↔ e = d := List.mem_singleton
  have da := (one d).mpr rfl
  have dc := (mem d).mpr rfl
  have lab := (out.labels.left d da).trans (rd.label d da)
  have empty := assign.effect.events
  apply Denotes.seq (.read rd) (.read second)
  refine ⟨⟨?_, out.union.left, ?_⟩, ⟨out.labels.left, ?_⟩, ?_, ?_, ?_, out.wf, out.wfLeft⟩
  · simp [out.union.events, empty, one, mem]
  · simp [mem, second.dep, dep_irrefl]
  · intro e he
    rw [(mem e).mp he, lab, second.label d dc]
  · intro e w
    rw [out.pre e w]
    by_cases eq : e = d
    · subst e
      have pre : C.pre d = .q x := by simp [C, readAlternatives, Model.ofNamed]
      simp [seqPre, empty, dc, da, lab, Action.isRead, weak w, pre, read_single rd one]
      simp [Formula.Holds, Formula.eval, World.setReg]; grind
    · simp [seqPre, empty, mem, one, eq]
  · intro D p w
    rw [out.transform D p w]
    simp only [seqFamily, Function.comp_apply, read_single rd one, read_single second mem,
      assign.effect.transform D p _]
    simp [Formula.Holds, Expr.eval, World.setReg]
  · intro w
    rw [out.termination w]
    simp [seqTerm, read_single rd one, assign.effect.termination _, read_terminates second _]

/-- Coq permits a stronger R3 than the draft. Even with a label-consistent
precondition, the bare read/copy result need not denote two reads.
This counterexample concerns unrestricted membership and is incomplete. -/
theorem redundant_read_obstruction (α : ThreadId) (r s : Reg) (x : Loc) :
    ∃ P : Model, P.events = [1] ∧ P.Consistent (P.pre 1) ∧ ¬ P.Complete ∧
      Denotes α (.seq (.read r x .relaxed) (.assign s (.reg r))) P ∧
      ¬ Denotes α (.seq (.read r x .relaxed) (.read s x .relaxed)) P := by
  let c : Copy := ⟨α, r, x, x, 1, 1⟩
  let p := (Formula.q x).conj (.eqEE (.reg r) (.val 0))
  let A := { c.load with pre := fun e => if e = 1 then p else .tt }
  have rd : Read A α r .relaxed x (fun _ => 1) (fun _ => .tt) := by
    have old := Copy.read c
    refine ⟨old.exclusive, old.label, ?_, ?_, old.transform, old.termination, old.dep, old.noERegs⟩
    · intro e w
      change (if e = 1 then p else .tt).Holds w → (if e ∈ [1] then Formula.q x else .tt).Holds w
      by_cases eq : e = 1 <;> simp [eq, p]; exact fun h _ => h
    · intro e he w
      have ne : e ≠ 1 := fun eq => he (eq ▸ List.mem_cons_self)
      simp [A, ne]
  let B := { Model.init with transform := fun _ => Formula.substReg s (.reg r) }
  have assign : Assign B s (.reg r) :=
    ⟨⟨rfl, fun _ _ _ => Iff.rfl, fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩, rfl⟩
  let P := buildSeq A B A.dep (dep_irrefl A) (dep_trans A)
  have seq : Seq P A B := by
    apply (buildSeq_iff (read_wf rd) (assign_wf assign) _ _ _).mpr
    simp [assign.effect.events]
  have es : P.events = [1] := rfl
  have pre : P.pre 1 = p := rfl
  let bad : World := ⟨fun _ => 0, fun _ => 1, fun _ => 0, fun _ => true⟩
  have fail : ¬ (P.pre 1).Holds bad := by
    rw [pre, holds_conj]; simp [bad, Formula.Holds, Formula.eval, Expr.eval]
  refine ⟨P, es, ?_, fun full => fail (full.pre 1 List.mem_cons_self bad), .seq (.read rd) (.assign assign) seq, ?_⟩
  · obtain ⟨w, h, q⟩ := (consistent_iff P _).mp (q_lconsistent P x)
    refine (consistent_iff P _).mpr ⟨w.setReg r 0, h, ?_⟩
    rw [pre, holds_conj]
    exact ⟨q, by simp [Formula.Holds, Formula.eval, Expr.eval, World.setReg]⟩
  intro den
  cases den with
  | seq left right both =>
    cases left with
    | read first =>
      cases right with
      | read second =>
        have one {M : Model} (proj : Projects P M) (ne : M.events ≠ []) :
            ∀ e, e ∈ M.events ↔ e = 1 := by
          have only (e : Event) (he : e ∈ M.events) : e = 1 := by simpa [es] using proj.sub e he
          obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ ne
          exact fun e => ⟨only e, fun eq => eq ▸ only a ha ▸ ha⟩
        have l := one (projects_left both.union both.labels) (read_nonempty first)
        have h := (one (projects_right both.union both.labels) (read_nonempty second) 1).mpr rfl
        have m := (l 1).mpr rfl
        have lab := (seq.labels.left 1 List.mem_cons_self).trans (rd.label 1 List.mem_cons_self)
        have val := ((both.labels.left 1 m).trans (first.label 1 m)).symm.trans lab
        simp at val
        apply fail
        rw [both.pre 1 bad]
        simp only [seqPre, m, h, ↓reduceIte, holds_disj]
        right
        rw [read_single first l]
        simp [bad, lab, Action.isRead, m, val]

end Silmaril.Proofs.Semantics.PwT
