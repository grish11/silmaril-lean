module

public import Silmaril.Semantics.PwT.Sequence.Defs
public import Silmaril.Semantics.PwT.Denotation.Thms

public section

namespace Silmaril.Proofs.Semantics.PwT
open Silmaril.Semantics Silmaril.Semantics.PwT

/-! ## Restriction of the result order -/

theorem projects_left {P A B : Model} (u : Union P A B) (l : LabelUnion P A B) :
    Projects P A := by
  refine ⟨fun e he => (u.events e).mpr (.inl he), l.left, ?_⟩
  intro d hd e he
  simpa [hd, he] using u.left d e

theorem projects_right {P A B : Model} (u : Union P A B) (l : LabelUnion P A B) :
    Projects P B := by
  refine ⟨fun e he => (u.events e).mpr (.inr he), l.right, ?_⟩
  intro d hd e he
  simpa [hd, he] using u.right d e

theorem projects_trans {P A B : Model} (h : Projects P A) (k : Projects A B) :
    Projects P B :=
  ⟨fun e he => h.sub e (k.sub e he),
    fun e he => (h.label e (k.sub e he)).trans (k.label e he),
    fun d hd e he => (h.order d (k.sub d hd) e (k.sub e he)).trans (k.order d hd e he)⟩

/-- Restriction by name is the public core's induced subpomset. No
predecessor closure or trace linearization is required. -/
theorem projects_induced {P A : Model} (h : Projects P A) :
    Nonempty (Pomset.Iso A.core (P.core.induced (fun i => (P.index.symm i).val ∈ A.events))) := by
  let target := {i : P.core.E // (P.index.symm i).val ∈ A.events}
  let includeName (a : Occurrence A.events) : Occurrence P.events := ⟨a.val, h.sub _ a.property⟩
  let f : Occurrence A.events ≃ target :=
    { toFun := fun a => ⟨P.index (includeName a), by simp [includeName, a.property]⟩
      invFun := fun i => ⟨(P.index.symm i.val).val, i.property⟩
      left_inv := by intro a; apply Subtype.ext; simp [includeName]
      right_inv := by intro i; apply Subtype.ext; simp [includeName] }
  let g := A.index.symm.trans f
  have atName (a : Occurrence A.events) : (g (A.index a)).val = P.index (includeName a) := by
    simp [g, f]
  refine ⟨⟨g, ?_, ?_⟩⟩
  · intro i j
    obtain ⟨a, rfl⟩ := A.index.surjective i
    obtain ⟨b, rfl⟩ := A.index.surjective j
    change P.core.lt (g (A.index a)).val (g (A.index b)).val ↔ _
    rw [atName, atName, ← dep_on, ← dep_on]
    exact h.order _ a.property _ b.property
  · intro i
    obtain ⟨a, rfl⟩ := A.index.surjective i
    change P.core.label (g (A.index a)).val = _
    rw [atName, ← label_on, ← label_on]
    exact h.label _ a.property

private theorem from_projects {P A B : Model} (a : Projects P A) (b : Projects P B)
    (cover : ∀ e, e ∈ P.events ↔ e ∈ A.events ∨ e ∈ B.events) : Union P A B := by
  have restr {X : Model} (x : Projects P X) (d e : Event) :
      (d ∈ X.events ∧ e ∈ X.events ∧ P.dep d e) ↔ X.dep d e := by
    constructor
    · rintro ⟨hd, he, h⟩; exact (x.order d hd e he).mp h
    · intro h
      obtain ⟨hd, he⟩ := dep_support X h
      exact ⟨hd, he, (x.order d hd e he).mpr h⟩
  exact ⟨cover, restr a, restr b⟩

/-! ## Sequential builder -/

theorem buildSeq_label (A B : Model) (edge : Event → Event → Prop)
    (irr : ∀ e, ¬ edge e e) (trans : ∀ {a b c}, edge a b → edge b c → edge a c) (e : Event) :
    (buildSeq A B edge irr trans).label e = seqLabel A B e := by
  change (Model.ofNamed (A.events ++ B.events) (seqLabel A B) edge irr trans
    A.pre A.transform A.termination).label e = _
  rw [ofNamed_label]
  by_cases he : e ∈ A.events ++ B.events
  · simp [he]
  · have ⟨ha, hb⟩ : e ∉ A.events ∧ e ∉ B.events := by simpa using he
    simp [he, seqLabel, ha, label_outside B e hb]

theorem buildSeq_dep (A B : Model) (edge : Event → Event → Prop)
    (irr : ∀ e, ¬ edge e e) (trans : ∀ {a b c}, edge a b → edge b c → edge a c) (d e : Event) :
    (buildSeq A B edge irr trans).dep d e ↔
      d ∈ A.events ++ B.events ∧ e ∈ A.events ++ B.events ∧ edge d e :=
  ofNamed_dep (A.events ++ B.events) (seqLabel A B) edge irr trans A.pre A.transform A.termination d e

theorem buildSeq_labels {A B : Model} (edge : Event → Event → Prop)
    (irr : ∀ e, ¬ edge e e) (trans : ∀ {a b c}, edge a b → edge b c → edge a c)
    (agree : ∀ e ∈ A.events, e ∈ B.events → A.label e = B.label e) :
    LabelUnion (buildSeq A B edge irr trans) A B := by
  constructor
  · intro e he; simp [buildSeq_label, seqLabel, he]
  · intro e he
    rw [buildSeq_label, seqLabel]
    by_cases ha : e ∈ A.events
    · simp [ha, agree e ha he]
    · simp [ha]

/-- The logical part of SeqBuilder.partial_wf needs only well-formed
operands and label agreement on overlap. Order is strict by construction. -/
theorem buildSeq_wf {A B : Model} (wa : A.WF) (wb : B.WF)
    (edge : Event → Event → Prop) (irr : ∀ e, ¬ edge e e)
    (trans : ∀ {a b c}, edge a b → edge b c → edge a c)
    (agree : ∀ e ∈ A.events, e ∈ B.events → A.label e = B.label e) :
    (buildSeq A B edge irr trans).WF := by
  let Q := buildSeq A B edge irr trans
  have es : Q.events = A.events ++ B.events := rfl
  have a : ∀ e ∈ A.events, e ∈ Q.events := fun _ he => List.mem_append_left _ he
  have b : ∀ e ∈ B.events, e ∈ Q.events := fun _ he => List.mem_append_right _ he
  have labels := buildSeq_labels edge irr trans agree
  change Q.WF
  constructor
  · have same : Q.support = (fun e => A.support e ∨ B.support e) :=
      funext fun e => propext (by simp [Model.support, es])
    rw [same]
    change IsFamily _ (seqFamily A.transform B.transform)
    exact family_seq wa.family wb.family
  · intro D p hc
    exact reflects_in wb b labels.right D p (reflects_in wa a labels.left D _ hc)
  · intro e he v D p w
    have left := wa.external e (fun h => he (a e h)) v D (B.transform D p)
    have right := wb.external e (fun h => he (b e h)) v D p
    exact (left w).trans (pt_respects (wa.family.pt D) right w)
  · intro w ht
    have hab := ((holds_conj w _ _).mp ht).2
    have hb : B.termination.Entails (B.transform Q.support .tt) := fun z hz =>
      wb.family.mono _ Q.support (fun e _ he => b e he) _ z (wb.term z hz)
    exact (wa.family.pt Q.support).mono hb w
      (wa.family.mono _ Q.support (fun e _ he => a e he) _ w hab)
  · intro e he w
    change (seqPre A.events B.events Q.label Q.dep A.pre B.pre A.transform e).Holds w ↔ _
    have ⟨ha, hb⟩ : e ∉ A.events ∧ e ∉ B.events := by simpa [es] using he
    simp [seqPre, ha, hb]

/-- Exact criterion for the supplied strict order. Cross edges are free
subject to strictness and the two induced-order equalities. -/
theorem buildSeq_iff {A B : Model} (wa : A.WF) (wb : B.WF)
    (edge : Event → Event → Prop) (irr : ∀ e, ¬ edge e e)
    (trans : ∀ {a b c}, edge a b → edge b c → edge a c) :
    Seq (buildSeq A B edge irr trans) A B ↔
      (∀ e ∈ A.events, e ∈ B.events → A.label e = B.label e) ∧
      (∀ d ∈ A.events, ∀ e ∈ A.events, edge d e ↔ A.dep d e) ∧
      (∀ d ∈ B.events, ∀ e ∈ B.events, edge d e ↔ B.dep d e) := by
  let Q := buildSeq A B edge irr trans
  have es (e : Event) : e ∈ Q.events ↔ e ∈ A.events ∨ e ∈ B.events := List.mem_append
  have a : ∀ e ∈ A.events, e ∈ Q.events := fun e he => (es e).mpr (.inl he)
  have b : ∀ e ∈ B.events, e ∈ Q.events := fun e he => (es e).mpr (.inr he)
  have ord (d : Event) (hd : d ∈ Q.events) (e : Event) (he : e ∈ Q.events) :
      Q.dep d e ↔ edge d e := by
    have eq := buildSeq_dep A B edge irr trans d e
    change Q.dep d e ↔ d ∈ Q.events ∧ e ∈ Q.events ∧ edge d e at eq
    simpa [hd, he] using eq
  constructor
  · intro h
    have left := projects_left h.union h.labels
    have right := projects_right h.union h.labels
    exact ⟨fun e ha hb => (left.label e ha).symm.trans (right.label e hb),
      fun d hd e he => (ord d (a d hd) e (a e he)).symm.trans (left.order d hd e he),
      fun d hd e he => (ord d (b d hd) e (b e he)).symm.trans (right.order d hd e he)⟩
  · rintro ⟨agree, left, right⟩
    have lbl := buildSeq_labels edge irr trans agree
    have qa : Projects Q A := ⟨a, lbl.left,
      fun d hd e he => (ord d (a d hd) e (a e he)).trans (left d hd e he)⟩
    have qb : Projects Q B := ⟨b, lbl.right,
      fun d hd e he => (ord d (b d hd) e (b e he)).trans (right d hd e he)⟩
    exact ⟨from_projects qa qb es, lbl, fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl,
      fun _ => Iff.rfl, buildSeq_wf wa wb _ _ _ agree, wa⟩

/-- Construct an intermediate witness by restricting the ambient order.
No disjointness or cross-product order is assumed. -/
theorem buildSeq_projects {P A B : Model} (a : Projects P A) (b : Projects P B)
    (wa : A.WF) (wb : B.WF) :
    Seq (buildSeq A B P.dep (dep_irrefl P) (dep_trans P)) A B ∧
      Projects P (buildSeq A B P.dep (dep_irrefl P) (dep_trans P)) := by
  let Q := buildSeq A B P.dep (dep_irrefl P) (dep_trans P)
  have es (e : Event) : e ∈ Q.events ↔ e ∈ A.events ∨ e ∈ B.events := List.mem_append
  have agree := fun e ha hb => (a.label e ha).symm.trans (b.label e hb)
  have seq : Seq Q A B := (buildSeq_iff wa wb _ _ _).mpr ⟨agree, a.order, b.order⟩
  have labels := seq.labels
  have proj : Projects P Q := by
    constructor
    · intro e he; exact ((es e).mp he).elim (a.sub e) (b.sub e)
    · intro e he
      rcases (es e).mp he with ha | hb
      · exact (a.label e ha).trans (labels.left e ha).symm
      · exact (b.label e hb).trans (labels.right e hb).symm
    · intro d hd e he
      have eq := buildSeq_dep A B P.dep (dep_irrefl P) (dep_trans P) d e
      change Q.dep d e ↔ d ∈ Q.events ∧ e ∈ Q.events ∧ P.dep d e at eq
      simpa [hd, he] using eq.symm
  exact ⟨seq, proj⟩

/-! ## A common dependency index for all projections

For a read we may use the ambient support in every factor. For a non-read
we may use the ambient strict predecessors. Agreement is needed only on
the factor's support, and only for a right event.
-/

private def context (P : Model) (e : Event) : EventSet :=
  if (P.label e).isRead then P.support else fun d => P.dep d e

private def joined (A B : Model) (D : EventSet) (e : Event) : Formula :=
  if e ∈ B.events then
    if e ∈ A.events then (A.pre e).disj (A.transform D (B.pre e))
    else A.transform D (B.pre e)
  else if e ∈ A.events then A.pre e else .tt

private theorem projects_self (P : Model) : Projects P P :=
  ⟨fun _ h => h, fun _ _ => rfl, fun _ _ _ _ => Iff.rfl⟩

private theorem pre_context {P Q A B : Model} (q : Projects P Q) (a : Projects Q A)
    (b : Projects Q B) (wa : A.WF) (e : Event) :
    (seqPre A.events B.events Q.label Q.dep A.pre B.pre A.transform e).Equiv
      (joined A B (context P e) e) := by
  intro w
  by_cases hb : e ∈ B.events
  · have index := family_agree wa.family
      (if (Q.label e).isRead then A.support else fun d => Q.dep d e) (context P e) (by
        intro d hd
        unfold context
        rw [q.label e (b.sub e hb)]
        split
        · exact ⟨fun _ => q.sub d (a.sub d hd), fun _ => hd⟩
        · exact (q.order d (a.sub d hd) e (b.sub e hb)).symm) (B.pre e) w
    unfold Model.support at index
    by_cases ha : e ∈ A.events <;> simp [seqPre, joined, ha, hb, index]
  · simp [seqPre, joined, hb]

private theorem seq_context {P Q A B : Model} (q : Projects P Q) (h : Seq Q A B) (e : Event) :
    (Q.pre e).Equiv (joined A B (context P e) e) :=
  fun w => (h.pre e w).trans (pre_context q (projects_left h.union h.labels)
    (projects_right h.union h.labels) h.wfLeft e w)

/-! ## Rebracketing -/

private theorem assoc_pre {P A B C AB BC : Model}
    (ab : Seq AB A B) (bc : Seq BC B C) (l : Projects P AB) (r : Projects P BC) (e : Event) :
    (joined AB C (context P e) e).Equiv (joined A BC (context P e) e) := by
  let D := context P e
  have left := seq_context l ab e
  have right := pt_respects (ab.wfLeft.family.pt D) (seq_context r bc e)
  have comp := ab.transform D (C.pre e)
  have disj := (ab.wfLeft.family.pt D).disj (B.pre e) (B.transform D (C.pre e))
  intro w
  change (joined AB C D e).Holds w ↔ (joined A BC D e).Holds w
  change (AB.pre e).Equiv (joined A B D e) at left
  change (A.transform D (BC.pre e)).Equiv (A.transform D (joined B C D e)) at right
  by_cases ha : e ∈ A.events <;> by_cases hb : e ∈ B.events <;> by_cases hc : e ∈ C.events <;>
    simp [joined, ab.union.events, bc.union.events, ha, hb, hc, left w, right w, comp w,
      seqFamily, disj w, or_assoc]

private theorem assoc_transform {A B C AB BC : Model} (ab : Seq AB A B) (bc : Seq BC B C)
    (D : EventSet) (p : Formula) :
    (seqFamily AB.transform C.transform D p).Equiv (seqFamily A.transform BC.transform D p) :=
  fun w => (ab.transform D _ w).trans (pt_respects (ab.wfLeft.family.pt D) (bc.transform D p) w).symm

private theorem assoc_term {A B C AB BC : Model} (ab : Seq AB A B) (bc : Seq BC B C) :
    (seqTerm AB.support AB.transform AB.termination C.termination).Equiv
      (seqTerm A.support A.transform A.termination BC.termination) := by
  have es : AB.support = (fun e => A.support e ∨ B.support e) :=
    funext fun e => propext (ab.union.events e)
  have assoc := seqTerm_assoc ab.wfLeft.family bc.wfLeft.family
    A.termination B.termination C.termination
  rw [← es] at assoc
  intro w
  simp only [seqTerm, holds_conj, ab.termination w, ab.transform _ _ w,
    pt_respects (ab.wfLeft.family.pt A.support) bc.termination w]
  simpa only [seqTerm, holds_conj] using assoc w

/-- Both intermediate orders must be the induced orders. Membership in
the two outer compositions is then equivalent for the very same result. -/
theorem rebracket {P A B C AB BC : Model} (ab : Seq AB A B) (bc : Seq BC B C)
    (l : Projects P AB) (r : Projects P BC) : Seq P AB C ↔ Seq P A BC := by
  have a := projects_trans l (projects_left ab.union ab.labels)
  have c := projects_trans r (projects_right bc.union bc.labels)
  have pre (e : Event) :
      (seqPre AB.events C.events P.label P.dep AB.pre C.pre AB.transform e).Equiv
        (seqPre A.events BC.events P.label P.dep A.pre BC.pre A.transform e) := fun w =>
    (pre_context (projects_self P) l c ab.wf e w).trans ((assoc_pre ab bc l r e w).trans
      (pre_context (projects_self P) a r ab.wfLeft e w).symm)
  constructor
  · intro h
    have cover (e : Event) : e ∈ P.events ↔ e ∈ A.events ∨ e ∈ BC.events := by
      rw [h.union.events, ab.union.events, bc.union.events, or_assoc]
    exact ⟨from_projects a r cover, ⟨a.label, r.label⟩, fun e w => (h.pre e w).trans (pre e w),
      fun D p w => (h.transform D p w).trans (assoc_transform ab bc D p w),
      fun w => (h.termination w).trans (assoc_term ab bc w), h.wf, ab.wfLeft⟩
  · intro h
    have cover (e : Event) : e ∈ P.events ↔ e ∈ AB.events ∨ e ∈ C.events := by
      rw [h.union.events, ab.union.events, bc.union.events, or_assoc]
    exact ⟨from_projects l c cover, ⟨l.label, c.label⟩, fun e w => (h.pre e w).trans (pre e w).symm,
      fun D p w => (h.transform D p w).trans (assoc_transform ab bc D p w).symm,
      fun w => (h.termination w).trans (assoc_term ab bc w).symm, h.wf, ab.wf⟩

theorem seq_assoc1 {α : ThreadId} {s t u : Stmt} {P : Model}
    (h : Denotes α (.seq (.seq s t) u) P) : Denotes α (.seq s (.seq t u)) P := by
  cases h with
  | seq left c outer =>
    cases left with
    | seq a b ab =>
      have l := projects_left outer.union outer.labels
      have pb := projects_trans l (projects_right ab.union ab.labels)
      have pc := projects_right outer.union outer.labels
      obtain ⟨bc, r⟩ := buildSeq_projects pb pc (denotes_wf b) (denotes_wf c)
      exact .seq a (.seq b c bc) ((rebracket ab bc l r).mp outer)

theorem seq_assoc2 {α : ThreadId} {s t u : Stmt} {P : Model}
    (h : Denotes α (.seq s (.seq t u)) P) : Denotes α (.seq (.seq s t) u) P := by
  cases h with
  | seq a right outer =>
    cases right with
    | seq b c bc =>
      have r := projects_right outer.union outer.labels
      have pa := projects_left outer.union outer.labels
      have pb := projects_trans r (projects_left bc.union bc.labels)
      obtain ⟨ab, l⟩ := buildSeq_projects pa pb (denotes_wf a) (denotes_wf b)
      exact .seq (.seq a b ab) c ((rebracket ab bc l r).mpr outer)

/-- Lemma 4.5b for the Coq profile, without a disjointness premise. -/
theorem seq_assoc (α : ThreadId) (s t u : Stmt) (P : Model) :
    Denotes α (.seq s (.seq t u)) P ↔ Denotes α (.seq (.seq s t) u) P :=
  ⟨seq_assoc2, seq_assoc1⟩

/-! ## Distributing a common suffix over a conditional -/

private theorem branch_pre {P A B C AB AC BC : Model} {g : Formula}
    (h : Branch AB A B g) (ac : Seq AC A C) (bc : Seq BC B C)
    (l : Projects P AC) (r : Projects P BC) (e : Event) :
    (joined AB C (context P e) e).Equiv (ifPre AC BC g e) := by
  intro w
  have left := seq_context l ac e w
  have right := seq_context r bc e w
  have tr := h.transform (context P e) (C.pre e) w
  by_cases ha : e ∈ A.events <;> by_cases hb : e ∈ B.events <;> by_cases hc : e ∈ C.events <;>
    simp [joined, ifPre, h.union.events, ac.union.events, bc.union.events, ha, hb, hc,
      left, right, h.pre e w, tr, choose] <;> grind

private theorem branch_term {A B C AB AC BC : Model} {g : Formula}
    (h : Branch AB A B g) (ac : Seq AC A C) (bc : Seq BC B C) :
    (seqTerm AB.support AB.transform AB.termination C.termination).Equiv
      ((g.conj AC.termination).disj (g.neg.conj BC.termination)) := by
  have left := family_agree ac.wfLeft.family AB.support A.support
    (fun e he => ⟨fun _ => he, fun _ => (h.union.events e).mpr (.inl he)⟩) C.termination
  have right := family_agree bc.wfLeft.family AB.support B.support
    (fun e he => ⟨fun _ => he, fun _ => (h.union.events e).mpr (.inr he)⟩) C.termination
  intro w
  by_cases hg : g.Holds w <;>
    simp [seqTerm, h.termination w, h.transform _ _ w, choose, hg, left w, right w,
      ac.termination w, bc.termination w]

theorem distribute_suffix {P A B C AB AC BC : Model} {g : Formula}
    (outer : Seq P AB C) (h : Branch AB A B g) (ac : Seq AC A C) (bc : Seq BC B C)
    (l : Projects P AC) (r : Projects P BC) : Branch P AC BC g := by
  have cover (e : Event) : e ∈ P.events ↔ e ∈ AC.events ∨ e ∈ BC.events := by
    rw [outer.union.events, h.union.events, ac.union.events, bc.union.events]
    grind
  refine ⟨from_projects l r cover, ⟨l.label, r.label⟩, ?_, ?_, ?_, outer.wf⟩
  · exact fun e w => (seq_context (projects_self P) outer e w).trans (branch_pre h ac bc l r e w)
  · intro D p w
    simp [outer.transform D p w, seqFamily, h.transform _ _ w, choose,
      ac.transform D p w, bc.transform D p w]
  · exact fun w => (outer.termination w).trans (branch_term h ac bc w)

/-- Lemma 4.6e, in the direction mechanized by IfClosure.v. -/
theorem if_closure {α : ThreadId} {e : Expr} {s t u : Stmt} {P : Model}
    (h : Denotes α (.seq (.ite e s t) u) P) :
    Denotes α (.ite e (.seq s u) (.seq t u)) P := by
  cases h with
  | seq branches c outer =>
    cases branches with
    | ite a b branch =>
      have p := projects_left outer.union outer.labels
      have pa := projects_trans p (projects_left branch.union branch.labels)
      have pb := projects_trans p (projects_right branch.union branch.labels)
      have pc := projects_right outer.union outer.labels
      obtain ⟨ac, l⟩ := buildSeq_projects pa pc (denotes_wf a) (denotes_wf c)
      obtain ⟨bc, r⟩ := buildSeq_projects pb pc (denotes_wf b) (denotes_wf c)
      exact .ite (.seq a c ac) (.seq b c bc) (distribute_suffix outer branch ac bc l r)

/-- The inclusion in Lemma 4.6c. The two branches may use identical names. -/
theorem if_same {α : ThreadId} {s : Stmt} {P : Model} (e : Expr) (h : Denotes α s P) :
    Denotes α (.ite e s s) P := by
  have wf := denotes_wf h
  let g := Formula.neg (.eqEE e (.val 0))
  apply Denotes.ite h h
  change Branch P P P g
  refine ⟨from_projects (projects_self P) (projects_self P) (by simp),
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩, ?_, ?_, ?_, wf⟩
  · intro d w
    by_cases hd : d ∈ P.events
    · by_cases hg : g.Holds w <;> simp [ifPre, hd, hg]
    · simpa [ifPre, hd] using wf.outside d hd w
  · intro D p w
    by_cases hg : g.Holds w <;> simp [choose, hg]
  · intro w
    by_cases hg : g.Holds w <;> simp [hg]

end Silmaril.Proofs.Semantics.PwT
