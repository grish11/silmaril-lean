module

public import Silmaril.Semantics.PwT.DraftObservation.Defs
public import Silmaril.Semantics.PwT.DraftFragment.Thms
public import Silmaril.Semantics.PwT.DraftAssoc.Thms

public section

namespace Silmaril.Proofs.Semantics.PwT
open Silmaril.Semantics Silmaril.Semantics.PwT

variable {a : DraftRead} {α : ThreadId} {P Q A B C T : Model} {r s : Reg} {x y z : Loc} {i j m : Value}

/-! ## A read with a nonvacuous R4 premise -/

private def Evaluates (A : Model) (w u : World) : Prop :=
  ∀ D p, (A.transform D p).Holds w ↔ p.Holds u

/-- When Q is false or the load labels agree, R4 tests exactly
one updated world at every dependency index. -/
theorem DraftRead.Reads.evaluates (rd : a.Reads α r x A) {w : World}
    (dom : a.InDomain w) (valid : ¬ w.q x ∨ A.Agrees w) :
    ∃ e ∈ A.events, a.InDomain (w.setReg r (w.ereg e)) ∧
      ∀ D p, (A.transform D p).Holds w ↔ p.Holds (w.setReg r (w.ereg e)) := by
  obtain ⟨b, same, rfl, rfl, _, h⟩ := rd
  have dv : b.InDomain w := by simpa only [DraftRead.InDomain, same] using dom
  obtain ⟨e, he, g⟩ := h.toClauses.result_iff.mp h w dv
  have mem := (h.events e).mpr he
  have matchValue : (A.pre e).Holds w → b.value e = w.ereg e := by
    intro k
    rcases valid with off | agree
    · exact ((h.toClauses.no_q dv off).1 e k).elim
    · exact (agree e _ ((mem_theta A e _).mpr
        ⟨mem, false, b.mode, b.x, congrArg Action.label (h.label e mem)⟩)).symm
  refine ⟨e, mem, ⟨dom.1, ?_, dom.2.2⟩, ?_⟩
  · intro t
    simp only [World.setReg]
    split <;> first | exact dom.2.2 e | exact dom.2.1 t
  · intro D p
    rw [h.toClauses.holds_transform D p dv]
    refine ⟨fun k => k.1 e mem g (fun u => .inl (matchValue u)), fun k => ⟨?_, ?_⟩⟩
    · intro f hf gf _
      rw [h.exclusive w dv f ((h.events f).mp hf) e he gf g]
      exact k
    · exact fun none => (none ⟨e, he, g⟩).elim

private theorem seq_pre_at (seq : a.SeqOn P A B) {w u : World} (dom : a.InDomain w)
    (eval : Evaluates A w u) (e : Event) :
    (P.pre e).Holds w ↔ (A.pre e).Holds w ∨ (B.pre e).Holds u := by
  by_cases he : e ∈ P.events
  · rw [seq.pre e he w dom, DraftRead.seqCondition, holds_disj, eval]
  · have no := mt (seq.union.events e).mpr he
    simp only [seq.outside e he, seq.left.outside e (fun h => no (.inl h)),
      seq.right.outside e (fun h => no (.inr h)), holds_ff, or_false]

private theorem bracket_pre (h : DraftRead.Bracketed a.SeqOn P A B C)
    {w u v : World} (dw : a.InDomain w) (du : a.InDomain u)
    (ea : Evaluates A w u) (eb : Evaluates B u v) (e : Event) :
    (P.pre e).Holds w ↔ (A.pre e).Holds w ∨ (B.pre e).Holds u ∨ (C.pre e).Holds v := by
  rcases h with ⟨AB, ab, l⟩ | ⟨BC, bc, t⟩
  · have both : Evaluates AB w v := by
      intro D p
      rw [ab.transform D p w dw, seqFamily, Function.comp_apply, ea, eb]
    rw [seq_pre_at l dw both, seq_pre_at ab dw ea, or_assoc]
  · rw [seq_pre_at t dw ea, seq_pre_at bc du eb]

theorem DraftRead.Bracketed.of_total (h : DraftRead.Bracketed a.SeqTotal P A B C) :
    DraftRead.Bracketed a.SeqOn P A B C := by
  rcases h with ⟨AB, ab, l⟩ | ⟨BC, bc, t⟩
  · exact .inl ⟨AB, ab.1, l.1⟩
  · exact .inr ⟨BC, bc.1, t.1⟩

/-- Common read witnesses suffice. The suffix can be any lawful
operand. No agreement about order or disjointness is needed. -/
theorem DraftRead.Bracketed.pre_agree (ha : a.Reads α r x A) (hb : a.Reads α s y B)
    (l : DraftRead.Bracketed a.SeqOn P A B C) (t : DraftRead.Bracketed a.SeqOn Q A B C)
    {w : World} (dom : a.InDomain w) (va : ¬ w.q x ∨ A.Agrees w) (vb : ¬ w.q y ∨ B.Agrees w)
    (e : Event) : (P.pre e).Holds w ↔ (Q.pre e).Holds w := by
  obtain ⟨d, _, du, ea⟩ := DraftRead.Reads.evaluates ha dom va
  obtain ⟨f, _, _, eb⟩ := DraftRead.Reads.evaluates hb du vb
  exact (bracket_pre l dom du ea eb e).trans (bracket_pre t dom du ea eb e).symm

private theorem projections (h : DraftRead.Bracketed a.SeqOn P A B C) :
    Projects P A ∧ Projects P B ∧ Projects P C := by
  rcases h with ⟨AB, ab, l⟩ | ⟨BC, bc, t⟩
  · have pl := projects_left l.union l.labels
    exact ⟨projects_trans pl (projects_left ab.union ab.labels),
      projects_trans pl (projects_right ab.union ab.labels), projects_right l.union l.labels⟩
  · have pr := projects_right t.union t.labels
    exact ⟨projects_left t.union t.labels, projects_trans pr (projects_left bc.union bc.labels),
      projects_trans pr (projects_right bc.union bc.labels)⟩

private theorem apart_store (pa : Projects P A) (pc : Projects P C)
    (ha : a.Reads α r x A) (hc : a.Stores α z m C) {e : Event} (he : e ∈ A.events) :
    e ∉ C.events := by
  intro hc'
  obtain ⟨_, _, _, _, _, rd⟩ := ha
  obtain ⟨_, _, _, _, _, _, lbl, _⟩ := hc
  have eq := (pa.label e he).symm.trans (pc.label e hc')
  rw [rd.label e he, lbl e hc'] at eq
  cases eq

private theorem off_pre (ha : a.Reads α r x A) {w : World} (dom : a.InDomain w) (off : ¬ w.q x) :
    ∀ e, ¬ (A.pre e).Holds w := by
  obtain ⟨b, same, _, rfl, _, h⟩ := ha
  have dv : b.InDomain w := by simpa only [DraftRead.InDomain, same] using dom
  exact (h.toClauses.no_q dv off).1

/-- C3 fails for every choice of leaves, even with overlapping reads
of the same location. A trailing write cannot initialize them. -/
theorem DraftRead.Bracketed.incomplete (h : DraftRead.Bracketed a.SeqOn P A B C)
    (ha : a.Reads α r x A) (hb : a.Reads α s y B) (hc : a.Stores α z m C) :
    ¬ a.CompleteOn P := by
  let w : World := ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => false⟩
  have dom : a.InDomain w := ⟨fun _ => a.zero, fun _ => a.zero, fun _ => a.zero⟩
  obtain ⟨e, he, du, ea⟩ := DraftRead.Reads.evaluates ha dom (.inl Bool.false_ne_true)
  obtain ⟨_, _, _, eb⟩ := DraftRead.Reads.evaluates hb du (.inl Bool.false_ne_true)
  obtain ⟨pa, _, pc⟩ := projections h
  intro c
  rcases (bracket_pre h dom du ea eb e).mp (c.pre e (pa.sub e he) w dom) with k | k | k
  · exact off_pre ha dom Bool.false_ne_true e k
  · exact off_pre hb du Bool.false_ne_true e k
  · rw [hc.2.1.outside e (apart_store pa pc ha hc he)] at k
    exact holds_ff _ k

private def labelWorld (a : DraftRead) (P : Model) : World :=
  ⟨fun _ => 0, fun _ => 0, fun e =>
    let v := (P.label e).val.getD 0
    if v ∈ a.values then v else 0, fun _ => true⟩

private theorem agrees_at (pa : Projects P A) (ha : a.Reads α r x A) :
    A.Agrees (labelWorld a P) := by
  obtain ⟨b, same, _, _, _, h⟩ := ha
  intro e v hv
  obtain ⟨he, _, _, _, eq⟩ := (mem_theta A e v).mp hv
  rw [h.label e he] at eq
  cases eq
  have mem := (same _).mp (b.inRange e ((h.events e).mp he))
  simp [labelWorld, pa.label e he, h.label e he, Action.val, mem]

/-- S2 makes agreement simultaneous even at shared names.
Both Q symbols can be true in the witnessing world. -/
theorem DraftRead.Bracketed.agree_exists (h : DraftRead.Bracketed a.SeqOn P A B C)
    (ha : a.Reads α r x A) (hb : a.Reads α s y B) :
    ∃ w, a.InDomain w ∧ w.q x ∧ w.q y ∧ A.Agrees w ∧ B.Agrees w := by
  obtain ⟨pa, pb, _⟩ := projections h
  let w := labelWorld a P
  have dom : a.InDomain w := by
    refine ⟨fun _ => a.zero, fun _ => a.zero, ?_⟩
    intro e
    simp only [w, labelWorld]
    split <;> first | assumption | exact a.zero
  exact ⟨w, dom, rfl, rfl, agrees_at pa ha, agrees_at pb hb⟩

/-! ## Completeness after two singleton literal initializers -/

private theorem apart_read (pa : Projects P A) (pb : Projects P B)
    (ha : a.Reads α r x A) (hb : a.Reads α s y B) (ne : x ≠ y) {e : Event} (he : e ∈ A.events) :
    e ∉ B.events := by
  intro hf
  obtain ⟨_, _, _, rfl, _, u⟩ := ha
  obtain ⟨_, _, _, rfl, _, v⟩ := hb
  have eq := (pa.label e he).symm.trans (pb.label e hf)
  rw [u.label e he, v.label e hf] at eq
  exact ne (Option.some.inj (congrArg Action.loc eq))

private theorem unique_at (rd : a.Reads α r x A) {w : World} (dom : a.InDomain w)
    (all : ∀ e ∈ A.events, (A.pre e).Holds w) : ∃! e, e ∈ A.events := by
  obtain ⟨b, same, _, _, _, h⟩ := rd
  have dv : b.InDomain w := by simpa only [DraftRead.InDomain, same] using dom
  obtain ⟨e, he, ge⟩ := h.toClauses.result_iff.mp h w dv
  refine ⟨e, (h.events e).mpr he, ?_⟩
  intro f hf
  have gf := (h.pre f hf w dv).mp (all f hf)
  rw [DraftRead.pre, ite_eq_left ((h.events f).mp hf), holds_conj] at gf
  exact h.exclusive w dv f ((h.events f).mp hf) e he gf.1 ge

private theorem literal_dom {w : World} (dom : a.InDomain w) (hi : i ∈ a.values) (x : Loc) :
    a.InDomain (afterInit w x i) :=
  DraftRead.afterInit_inDomain (a := { a with x := x }) hi dom

private theorem strip_literal {h : Event}
    (seq : a.SeqOn T (({ a with x := x } : DraftRead).initWrite α h i) P)
    {e : Event} (he : e ∈ P.events) (load : (P.label e).isRead) {w : World} (dom : a.InDomain w) :
    (T.pre e).Holds w → (P.pre e).Holds (afterInit w x i) := by
  let b := { a with x := x }
  have no : e ∉ (b.initWrite α h i).events := by
    intro mem
    have eq := (seq.labels.right e he).symm.trans (seq.labels.left e mem)
    have eh : e = h := List.mem_singleton.mp mem
    rw [eq, eh, (b.initWrite_spec α h i).2.1] at load
    cases load
  rw [seq_pre_at seq dom (fun D p => b.initWrite_eval α h i D p w), seq.left.outside e no]
  exact fun k => k.resolve_left (holds_ff w)

private theorem read_at (pa : Projects P A) (ha : a.Reads α r x A) {e : Event} (he : e ∈ A.events) :
    (P.label e).isRead := by
  obtain ⟨_, _, _, _, _, rd⟩ := ha
  rw [pa.label e he, rd.label e he]
  rfl

/-- C3 forces singleton read supports even if the trailing store has
arbitrary alternatives. One common label-agreeing valuation suffices. -/
theorem DraftRead.Bracketed.unique_reads (h : DraftRead.Bracketed a.SeqOn P A B C)
    (ha : a.Reads α r x A) (hb : a.Reads α s y B) (hc : a.Stores α z m C) (ne : x ≠ y)
    (init : a.Prefix α x y i j T P) (complete : a.CompleteOn T) :
    (∃! e, e ∈ A.events) ∧ (∃! e, e ∈ B.events) := by
  obtain ⟨hi, hj, _, _, M, sx, sy⟩ := init
  obtain ⟨pa, pb, pc⟩ := projections h
  obtain ⟨w, dom, _, _, aa, ba⟩ := DraftRead.Bracketed.agree_exists h ha hb
  have dx := literal_dom dom hi x
  have dy := literal_dom dx hj y
  obtain ⟨_, _, du, ea⟩ := DraftRead.Reads.evaluates ha dy (.inr aa)
  obtain ⟨_, _, _, eb⟩ := DraftRead.Reads.evaluates hb du (.inr ba)
  have all (e : Event) (he : e ∈ P.events) (load : (P.label e).isRead) :
      (P.pre e).Holds (afterInit (afterInit w x i) y j) := by
    have hm := (sy.union.events e).mpr (.inr he)
    apply strip_literal sy he load dx
    apply strip_literal sx hm (by rw [sy.labels.right e he]; exact load) dom
    exact complete.pre e ((sx.union.events e).mpr (.inr hm)) w dom
  have outside {N : Model} (law : a.LawsOn N) {e : Event} (no : e ∉ N.events) (v : World) :
      ¬ (N.pre e).Holds v := by rw [law.outside e no]; exact holds_ff v
  have laws : a.LawsOn A ∧ a.LawsOn B := by
    rcases h with ⟨_, ab, _⟩ | ⟨_, bc, t⟩
    · exact ⟨ab.left, ab.right⟩
    · exact ⟨t.left, bc.left⟩
  constructor
  · apply unique_at ha dy
    intro e he
    have k := (bracket_pre h dy du ea eb e).mp (all e (pa.sub e he) (read_at pa ha he))
    exact k.resolve_right (fun u => u.elim (outside laws.2 (apart_read pa pb ha hb ne he) _)
      (outside hc.2.1 (apart_store pa pc ha hc he) _))
  · apply unique_at hb du
    intro e he
    have k := (bracket_pre h dy du ea eb e).mp (all e (pb.sub e he) (read_at pb hb he))
    exact (k.resolve_left (outside laws.1 (apart_read pb pa hb ha ne.symm he) _)).resolve_right
      (outside hc.2.1 (apart_store pb pc hb hc he) _)

private def Ready (a : DraftRead) (x y : Loc) (p : Formula) : Prop :=
  ∀ w, a.InDomain w → w.q x → w.q y → p.Holds w

private def EnabledAtBoth (a : DraftRead) (x y : Loc) (P : Model) : Prop :=
  (∀ e ∈ P.events, Ready a x y (P.pre e)) ∧ Ready a x y P.termination

private def PreservesBoth (a : DraftRead) (x y : Loc) (A : Model) : Prop :=
  ∀ D p, Ready a x y p → Ready a x y (A.transform D p)

private theorem read_ready (rd : a.Reads α r z A) (atLoc : z = x ∨ z = y)
    (one : ∃! e, e ∈ A.events) : EnabledAtBoth a x y A ∧ PreservesBoth a x y A := by
  obtain ⟨b, same, _, rfl, mode, h⟩ := rd
  have dv (w : World) : b.InDomain w ↔ a.InDomain w := by simp only [DraftRead.InDomain, same]
  refine ⟨⟨?_, fun w dom _ _ => (h.toClauses.holds_termination ((dv w).mpr dom)).mpr (.inl mode)⟩, ?_⟩
  · intro e he w dom qx qy
    have dw := (dv w).mpr dom
    obtain ⟨f, hf, g⟩ := h.toClauses.result_iff.mp h w dw
    have eq := one.unique ((h.events f).mpr hf) he
    rw [h.pre e he w dw, DraftRead.pre, ite_eq_left ((h.events e).mp he), holds_conj]
    exact ⟨eq ▸ g, atLoc.elim (fun u => u.symm ▸ qx) (fun u => u.symm ▸ qy)⟩
  · intro D p ready w dom qx qy
    have dw := (dv w).mpr dom
    rw [h.transform D p w dw, DraftRead.holds_transform]
    exact fun _ req => ready _ ((dv _).mp (b.requires_inDomain dw req)) qx qy

private theorem seq_ready (seq : a.SeqOn P A B)
    (ha : EnabledAtBoth a x y A) (hb : EnabledAtBoth a x y B) (tr : PreservesBoth a x y A) :
    EnabledAtBoth a x y P := by
  constructor
  · intro e he w dom qx qy
    rw [seq.pre e he w dom, DraftRead.seqCondition, holds_disj]
    rcases (seq.union.events e).mp he with u | v
    · exact .inl (ha.1 e u w dom qx qy)
    · exact .inr (tr _ _ (hb.1 e v) w dom qx qy)
  · intro w dom qx qy
    rw [seq.termination w dom, seqTerm, holds_conj]
    exact ⟨ha.2 w dom qx qy, tr _ _ hb.2 w dom qx qy⟩

private theorem lift_literal {h : Event}
    (seq : a.SeqOn T (({ a with x := x } : DraftRead).initWrite α h i) P)
    (hi : i ∈ a.values) {w : World} (dom : a.InDomain w)
    (pre : ∀ e ∈ P.events, (P.pre e).Holds (afterInit w x i))
    (term : P.termination.Holds (afterInit w x i)) :
    (∀ e ∈ T.events, (T.pre e).Holds w) ∧ T.termination.Holds w := by
  let b := { a with x := x }
  have complete := b.initWrite_complete α h i hi
  constructor
  · intro e he
    rw [seq_pre_at seq dom (fun D p => b.initWrite_eval α h i D p w)]
    exact ((seq.union.events e).mp he).imp (fun u => complete.pre e u w dom) (pre e)
  · rw [seq.termination w dom, seqTerm, holds_conj, DraftRead.initWrite_eval]
    exact ⟨complete.term w dom, term⟩

/-- For a complete literal-store leaf the name test is also
sufficient. C3 and C5 quantify over all worlds in the domain,
including worlds that disagree with either load label. -/
theorem DraftRead.Bracketed.initialized_iff (h : DraftRead.Bracketed a.SeqOn P A B C)
    (ha : a.Reads α r x A) (hb : a.Reads α s y B) (hc : a.Stores α z m C) (ne : x ≠ y)
    (init : a.Prefix α x y i j T P) (store : a.CompleteOn C) :
    a.CompleteOn T ↔ (∃! e, e ∈ A.events) ∧ (∃! e, e ∈ B.events) := by
  refine ⟨DraftRead.Bracketed.unique_reads h ha hb hc ne init, ?_⟩
  rintro ⟨ua, ub⟩
  obtain ⟨ka, ta⟩ := read_ready (y := y) ha (.inl rfl) ua
  obtain ⟨kb, tb⟩ := read_ready (x := x) hb (.inr rfl) ub
  have kc : EnabledAtBoth a x y C :=
    ⟨fun e he w dom _ _ => store.pre e he w dom, fun w dom _ _ => store.term w dom⟩
  have enabled : EnabledAtBoth a x y P := by
    rcases h with ⟨_, ab, l⟩ | ⟨_, bc, t⟩
    · apply seq_ready l (seq_ready ab ka kb ta) kc
      intro D p ready w dom qx qy
      rw [ab.transform D p w dom, seqFamily, Function.comp_apply]
      exact ta D _ (tb D p ready) w dom qx qy
    · exact seq_ready t ka (seq_ready bc kb kc tb) ta
  obtain ⟨hi, hj, _, _, _, sx, sy⟩ := init
  have both (w : World) (dom : a.InDomain w) :
      (∀ e ∈ T.events, (T.pre e).Holds w) ∧ T.termination.Holds w := by
    have dx := literal_dom dom hi x
    have dy := literal_dom dx hj y
    let v := afterInit (afterInit w x i) y j
    have qx : v.q x := by simp [v, afterInit, World.setQ, World.setLoc]
    have qy : v.q y := by simp [v, afterInit, World.setQ, World.setLoc]
    have mid := lift_literal sy hj dx (fun e he => enabled.1 e he v dy qx qy) (enabled.2 v dy qx qy)
    exact lift_literal sx hi dom mid.1 mid.2
  exact ⟨sx.lawsOn, fun e he w dom => (both w dom).1 e he, fun w dom => (both w dom).2⟩

/-! ## Obstruction when S3 is extended to all names -/

/-- Set Q, let the location equal the unique load label, and give
its event register a different value. R4 then accepts false even
at the empty index. All-name S3 forbids this. -/
theorem DraftRead.Reads.not_total_singleton (rd : a.Reads α r x A) (one : ∃! e, e ∈ A.events) :
    ¬ a.SeqTotal P A B := by
  obtain ⟨b, same, _, _, _, h⟩ := rd
  obtain ⟨e, he, only⟩ := one
  let v := b.value e
  let u := if v = 0 then 1 else 0
  have diff : v ≠ u := by simp [u]; split <;> simp_all
  let w : World := ⟨fun _ => v, fun _ => 0, fun _ => u, fun _ => true⟩
  have dw : b.InDomain w := by
    refine ⟨fun _ => b.inRange e ((h.events e).mp he), fun _ => b.zero, ?_⟩
    intro f
    change u ∈ b.values
    unfold u
    split <;> first | exact b.one | exact b.zero
  have dom : a.InDomain w := by simpa only [DraftRead.InDomain, same] using dw
  intro seq
  apply holds_ff w
  apply (seq.1.all_names_iff.mp seq.2 w dom).mp
  rw [h.toClauses.holds_transform _ _ dw]
  refine ⟨?_, fun none => (none (h.toClauses.result_iff.mp h w dw)).elim⟩
  intro f hf g test
  have k : (A.pre f).Holds w := by
    rw [h.pre f hf w dw, DraftRead.pre, ite_eq_left ((h.events f).mp hf), holds_conj]
    exact ⟨g, rfl⟩
  rcases test k with eq | ⟨_, eq⟩
  · rw [only f hf] at eq
    exact (diff eq).elim
  · exact (diff eq).elim

/-- Even carrier-only prefix steps cannot give a complete result
if both steps inside the suffix require all-name S3. -/
theorem DraftRead.Bracketed.total_incomplete (h : DraftRead.Bracketed a.SeqTotal P A B C)
    (ha : a.Reads α r x A) (hb : a.Reads α s y B) (hc : a.Stores α z m C) (ne : x ≠ y)
    (init : a.Prefix α x y i j T P) : ¬ a.CompleteOn T := by
  intro complete
  have one := (DraftRead.Bracketed.unique_reads (DraftRead.Bracketed.of_total h)
    ha hb hc ne init complete).1
  rcases h with ⟨_, ab, _⟩ | ⟨_, _, t⟩
  · exact DraftRead.Reads.not_total_singleton ha one ab
  · exact DraftRead.Reads.not_total_singleton ha one t

/-! ## Exact complete results after initialization under carrier S3 -/

-- Recompute only the inner prefix precondition. A change to the
-- suffix that disappears after both writes leaves the outer T valid.
private theorem prefix_replace (init : a.Prefix α x y i j T P) (k : Event → Formula)
    (law : a.LawsOn { P with pre := k })
    (eqv : ∀ w, a.InDomain w → w.q x → w.q y → ∀ e, (P.pre e).Holds w ↔ (k e).Holds w) :
    a.Prefix α x y i j T { P with pre := k } := by
  obtain ⟨hi, hj, h, f, M, sx, sy⟩ := init
  let Y := ({ a with x := y } : DraftRead).initWrite α f j
  let Q := { P with pre := k }
  let N := { M with pre := fun e => if e ∈ M.events then DraftRead.seqCondition M Y Q e else .ff }
  have inner : a.SeqOn N Y Q :=
    ⟨sy.left, law, ⟨sy.union.events, sy.union.left, sy.union.right⟩, ⟨sy.labels.left, sy.labels.right⟩,
      fun _ no => ite_eq_right no, fun e he w _ => by
        change (if e ∈ M.events then DraftRead.seqCondition M Y Q e else .ff).Holds w ↔ _
        rw [ite_eq_left (show e ∈ M.events from he)]
        rfl,
      sy.transform, sy.termination⟩
  refine ⟨hi, hj, h, f, N, ?_, inner⟩
  refine ⟨sx.left, inner.lawsOn, ⟨sx.union.events, sx.union.left, sx.union.right⟩,
    ⟨sx.labels.left, sx.labels.right⟩, sx.outside, ?_, sx.transform, sx.termination⟩
  intro e he w dom
  let u := afterInit w x i
  let v := afterInit u y j
  have du := literal_dom dom hi x
  have dv := literal_dom du hj y
  have qx : v.q x := by simp [v, u, afterInit, World.setQ, World.setLoc]
  have qy : v.q y := by simp [v, afterInit, World.setQ, World.setLoc]
  have eval : Evaluates Y u v := fun D p => DraftRead.initWrite_eval _ α f j D p u
  have same : (M.pre e).Holds u ↔ (N.pre e).Holds u := by
    rw [seq_pre_at sy du eval, seq_pre_at inner du eval]
    exact or_congr Iff.rfl (eqv v dv qx qy e)
  rw [sx.pre e he w dom]
  simp only [DraftRead.seqCondition, holds_disj, DraftRead.initWrite_eval]
  exact or_congr Iff.rfl same

/-- Both trees can realize the same complete T with the same leaf
models. The store need not be complete. The suffix may change. -/
theorem DraftRead.complete_prefix_assoc (ha : a.Reads α r x A) (hb : a.Reads α s y B)
    (hc : a.Stores α z m C) (ne : x ≠ y) (complete : a.CompleteOn T) :
    (∃ P L, a.Prefix α x y i j T P ∧ a.SeqOn L A B ∧ a.SeqOn P L C) ↔
      (∃ Q R, a.Prefix α x y i j T Q ∧ a.SeqOn R B C ∧ a.SeqOn Q A R) := by
  by_cases one : ∃! e, e ∈ A.events
  · apply DraftRead.assoc_enabled_context
    intro P k init law eqv
    apply prefix_replace init k law
    intro w dom qx qy
    exact eqv w dom (fun d hd => (read_ready (y := y) ha (.inl rfl) one).1.1 d hd w dom qx qy)
  · apply iff_of_false
    · rintro ⟨P, L, init, ab, l⟩
      exact one (DraftRead.Bracketed.unique_reads (.inl ⟨L, ab, l⟩) ha hb hc ne init complete).1
    · rintro ⟨Q, R, init, bc, t⟩
      exact one (DraftRead.Bracketed.unique_reads (.inr ⟨R, bc, t⟩) ha hb hc ne init complete).1

/-- Pointwise equality of the complete initialized result sets of
the finite relaxed fragment. T itself, including its named pomset
and every logical field, is the observation on both sides. -/
theorem DraftRead.complete_read_read_store_assoc (ne : x ≠ y) (complete : a.CompleteOn T) :
    (∃ P, a.Prefix α x y i j T P ∧ DraftRead.seqSet a.SeqOn
      (DraftRead.seqSet a.SeqOn (a.Reads α r x) (a.Reads α s y)) (a.Stores α z m) P) ↔
    (∃ Q, a.Prefix α x y i j T Q ∧ DraftRead.seqSet a.SeqOn
      (a.Reads α r x) (DraftRead.seqSet a.SeqOn (a.Reads α s y) (a.Stores α z m)) Q) := by
  constructor
  · rintro ⟨P, init, L, C, ⟨A, B, ha, hb, ab⟩, hc, l⟩
    obtain ⟨Q, R, pre, bc, t⟩ := (DraftRead.complete_prefix_assoc ha hb hc ne complete).mp ⟨P, L, init, ab, l⟩
    exact ⟨Q, pre, A, R, ha, ⟨B, C, hb, hc, bc⟩, t⟩
  · rintro ⟨Q, init, A, R, ha, ⟨B, C, hb, hc, bc⟩, t⟩
    obtain ⟨P, L, pre, ab, l⟩ := (DraftRead.complete_prefix_assoc ha hb hc ne complete).mpr ⟨Q, R, init, bc, t⟩
    exact ⟨P, pre, L, C, ⟨A, B, ha, hb, ab⟩, hc, l⟩

end Silmaril.Proofs.Semantics.PwT
