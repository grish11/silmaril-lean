module

public import Silmaril.Semantics.PwT.DraftAssoc.Defs
public import Silmaril.Semantics.PwT.DraftSequence.Thms

public section

namespace Silmaril.Proofs.Semantics.PwT
open Silmaril.Semantics Silmaril.Semantics.PwT

variable {a : DraftRead} {P A B C AB BC : Model}

/-! ## A common order and a common dependency index -/

/-- Restrict the ambient order to the union. Shared labels and exact
operand orders follow from the two projections. -/
theorem DraftRead.buildOn_projects (pa : Projects P A) (pb : Projects P B)
    (wa : a.LawsOn A) (wb : a.LawsOn B) :
    a.SeqOn (DraftRead.buildOn A B P.dep (dep_irrefl P) (dep_trans P)) A B ∧
      Projects P (DraftRead.buildOn A B P.dep (dep_irrefl P) (dep_trans P)) := by
  have s := (DraftRead.buildOn_iff wa wb P.dep (dep_irrefl P) (dep_trans P)).mpr
    ⟨fun e ha hb => (pa.label e ha).symm.trans (pb.label e hb), pa.order, pb.order⟩
  refine ⟨s, ?_, ?_, ?_⟩
  · intro e he
    exact ((s.union.events e).mp he).elim (pa.sub e) (pb.sub e)
  · intro e he
    rcases (s.union.events e).mp he with ha | hb
    · exact (pa.label e ha).trans (s.labels.left e ha).symm
    · exact (pb.label e hb).trans (s.labels.right e hb).symm
  · intro d hd e he
    change d ∈ A.events ++ B.events at hd
    change e ∈ A.events ++ B.events at he
    change P.dep d e ↔ (buildSeq A B P.dep (dep_irrefl P) (dep_trans P)).dep d e
    simp only [buildSeq_dep, hd, he, true_and]

private theorem condition_at {Q : Model} (wa : a.LawsOn A) (pa : Projects Q A)
    (pq : Projects P Q) {e : Event} (he : e ∈ Q.events) :
    a.EquivOn (DraftRead.seqCondition Q A B e)
      ((A.pre e).disj (A.transform (DraftRead.eventIndex P e) (B.pre e))) := by
  have same : ∀ d ∈ A.events,
      (if (Q.label e).isRead then A.support else fun c => Q.dep c e) d ↔ DraftRead.eventIndex P e d := by
    unfold DraftRead.eventIndex
    rw [pq.label e he]
    split
    · exact fun d hd => iff_of_true hd (pq.sub d (pa.sub d hd))
    · exact fun d hd => (pq.order d (pa.sub d hd) e he).symm
  intro w dom
  rw [DraftRead.seqCondition, holds_disj, holds_disj,
    wa.transport same (p := B.pre e) (fun _ _ => Iff.rfl) w dom]

/-- Absorption at the current world decides equality of the two
S3 equations there. The binary premises still hold on the whole domain. -/
theorem DraftRead.SeqOn.pre_assoc_at_iff (ab : a.SeqOn AB A B) (bc : a.SeqOn BC B C)
    (pl : Projects P AB) (pr : Projects P BC)
    (cover : ∀ e, e ∈ P.events ↔ e ∈ A.events ∨ e ∈ B.events ∨ e ∈ C.events)
    {w : World} (dom : a.InDomain w) :
    (∀ e ∈ P.events, (DraftRead.seqCondition P AB C e).Holds w ↔
      (DraftRead.seqCondition P A BC e).Holds w) ↔
    (∀ e ∈ A.events, e ∉ B.events → e ∉ C.events →
      (A.transform (DraftRead.eventIndex P e) (B.transform (DraftRead.eventIndex P e) .ff)).Holds w →
      (A.pre e).Holds w ∨ (A.transform (DraftRead.eventIndex P e) .ff).Holds w) := by
  have self : Projects P P := ⟨fun _ h => h, fun _ _ => rfl, fun _ _ _ _ => Iff.rfl⟩
  have la := projects_left ab.union ab.labels
  have rb := projects_left bc.union bc.labels
  have pa := projects_trans pl la
  have calcL (e : Event) (he : e ∈ P.events) :
      let D := DraftRead.eventIndex P e
      (DraftRead.seqCondition P AB C e).Holds w ↔
        (A.pre e).Holds w ∨ (A.transform D (B.pre e)).Holds w ∨
          (A.transform D (B.transform D (C.pre e))).Holds w := by
    dsimp only
    rw [condition_at ab.lawsOn pl self he w dom, holds_disj, ab.transform _ _ w dom,
      seqFamily, Function.comp_apply]
    by_cases hl : e ∈ AB.events
    · rw [ab.pre e hl w dom, condition_at ab.left la pl hl w dom, holds_disj, or_assoc]
    · have ha := ab.left.outside e (fun h => hl ((ab.union.events e).mpr (.inl h)))
      have hb := ab.right.outside e (fun h => hl ((ab.union.events e).mpr (.inr h)))
      rw [ab.outside e hl, ha, hb]
      simp only [holds_ff, false_or]
      exact ⟨Or.inr, fun h => h.elim (ab.left.mono _ (fun v _ f => (holds_ff v f).elim) w dom) id⟩
  dsimp only at calcL
  have calcR (e : Event) (he : e ∈ P.events) :=
    (condition_at (B := BC) ab.left pa self he w dom).trans (holds_disj _ _ _)
  constructor
  · intro eqv e ha hb hc extra
    have he := pa.sub e ha
    have no : e ∉ BC.events := fun k => ((bc.union.events e).mp k).elim hb hc
    have eq := eqv e he
    rw [calcL e he, calcR e he, bc.right.outside e hc, bc.outside e no] at eq
    exact eq.mp (.inr (.inr extra))
  · intro absorb e he
    rw [calcL e he, calcR e he]
    by_cases hr : e ∈ BC.events
    · let D := DraftRead.eventIndex P e
      have pre : a.EquivOn (BC.pre e) ((B.pre e).disj (B.transform D (C.pre e))) :=
        fun v dv => (bc.pre e hr v dv).trans (condition_at bc.left rb pr hr v dv)
      rw [ab.left.transport (C := D) (D := D) (fun _ _ => Iff.rfl) pre w dom,
        ab.left.disj _ _ _ w dom, holds_disj]
    · have hb : e ∉ B.events := fun k => hr ((bc.union.events e).mpr (.inl k))
      have hc : e ∉ C.events := fun k => hr ((bc.union.events e).mpr (.inr k))
      have ha := ((cover e).mp he).resolve_right (fun h => h.elim hb hc)
      rw [bc.left.outside e hb, bc.right.outside e hc, bc.outside e hr, ← or_assoc]
      exact ⟨fun h => h.elim id (absorb e ha hb hc), Or.inl⟩

/-- With both intermediates projected into the proposed result, S3
agrees everywhere on the carrier exactly under absorption. -/
theorem DraftRead.SeqOn.pre_assoc_iff (ab : a.SeqOn AB A B) (bc : a.SeqOn BC B C)
    (pl : Projects P AB) (pr : Projects P BC)
    (cover : ∀ e, e ∈ P.events ↔ e ∈ A.events ∨ e ∈ B.events ∨ e ∈ C.events) :
    (∀ e ∈ P.events, a.EquivOn (DraftRead.seqCondition P AB C e) (DraftRead.seqCondition P A BC e)) ↔
      a.Absorbs P A B C := by
  constructor
  · intro eqv e ha hb hc w dom
    exact (DraftRead.SeqOn.pre_assoc_at_iff ab bc pl pr cover dom).mp
      (fun d hd => eqv d hd w dom) e ha hb hc
  · intro absorb e he w dom
    exact (DraftRead.SeqOn.pre_assoc_at_iff ab bc pl pr cover dom).mpr
      (fun d hd nb nc => absorb d hd nb nc w dom) e he

/-! ## Changing the intermediate while preserving the exact outer model -/

private theorem union_of_cover (pa : Projects P A) (pb : Projects P B)
    (cover : ∀ e, e ∈ P.events ↔ e ∈ A.events ∨ e ∈ B.events) : Union P A B := by
  have restrict {X : Model} (x : Projects P X) (d e : Event) :
      (d ∈ X.events ∧ e ∈ X.events ∧ P.dep d e) ↔ X.dep d e := by
    constructor
    · rintro ⟨hd, he, de⟩; exact (x.order d hd e he).mp de
    · intro de
      obtain ⟨hd, he⟩ := dep_support X de
      exact ⟨hd, he, (x.order d hd e he).mpr de⟩
  exact ⟨cover, restrict pa, restrict pb⟩

private theorem necessary (ab : a.SeqOn AB A B) (l : a.SeqOn P AB C)
    (bc : a.SeqOn BC B C) (r : a.SeqOn P A BC) : a.Absorbs P A B C := by
  apply (DraftRead.SeqOn.pre_assoc_iff ab bc (projects_left l.union l.labels)
    (projects_right r.union r.labels) (fun e => by rw [r.union.events, bc.union.events])).mp
  exact fun e he w dom => (l.pre e he w dom).symm.trans (r.pre e he w dom)

private theorem outer_iff (ab : a.SeqOn AB A B) (bc : a.SeqOn BC B C)
    (pl : Projects P AB) (pr : Projects P BC)
    (cover : ∀ e, e ∈ P.events ↔ e ∈ A.events ∨ e ∈ B.events ∨ e ∈ C.events)
    (absorb : a.Absorbs P A B C) : a.SeqOn P AB C ↔ a.SeqOn P A BC := by
  have pa := projects_trans pl (projects_left ab.union ab.labels)
  have pc := projects_trans pr (projects_right bc.union bc.labels)
  have pre := (DraftRead.SeqOn.pre_assoc_iff ab bc pl pr cover).mpr absorb
  have l := (DraftRead.buildOn_projects pl pc ab.lawsOn bc.right).1
  have r := (DraftRead.buildOn_projects pa pr ab.left bc.lawsOn).1
  obtain ⟨tr, term⟩ := ab.rebracket_effects l bc r
  constructor
  · intro s
    exact ⟨ab.left, bc.lawsOn, union_of_cover pa pr (fun e => by rw [cover, bc.union.events]),
      ⟨pa.label, pr.label⟩, s.outside, fun e he w dom => (s.pre e he w dom).trans (pre e he w dom),
      fun D p w dom => (s.transform D p w dom).trans (tr D p w dom),
      fun w dom => (s.termination w dom).trans (term w dom)⟩
  · intro s
    exact ⟨ab.lawsOn, bc.right, union_of_cover pl pc (fun e => by rw [cover, ab.union.events, or_assoc]),
      ⟨pl.label, pc.label⟩, s.outside, fun e he w dom => (s.pre e he w dom).trans (pre e he w dom).symm,
      fun D p w dom => (s.transform D p w dom).trans (tr D p w dom).symm,
      fun w dom => (s.termination w dom).trans (term w dom).symm⟩

theorem DraftRead.SeqOn.assoc_right_iff (ab : a.SeqOn AB A B) (l : a.SeqOn P AB C) :
    (∃ BC, a.SeqOn BC B C ∧ a.SeqOn P A BC) ↔ a.Absorbs P A B C := by
  constructor
  · rintro ⟨_, bc, r⟩; exact necessary ab l bc r
  · intro absorb
    have pl := projects_left l.union l.labels
    have pb := projects_trans pl (projects_right ab.union ab.labels)
    obtain ⟨bc, pr⟩ := DraftRead.buildOn_projects pb (projects_right l.union l.labels) ab.right l.right
    exact ⟨_, bc, (outer_iff ab bc pl pr (fun e => by rw [l.union.events, ab.union.events, or_assoc])
      absorb).mp l⟩

theorem DraftRead.SeqOn.assoc_left_iff (bc : a.SeqOn BC B C) (r : a.SeqOn P A BC) :
    (∃ AB, a.SeqOn AB A B ∧ a.SeqOn P AB C) ↔ a.Absorbs P A B C := by
  constructor
  · rintro ⟨_, ab, l⟩; exact necessary ab l bc r
  · intro absorb
    have pr := projects_right r.union r.labels
    have pb := projects_trans pr (projects_left bc.union bc.labels)
    obtain ⟨ab, pl⟩ := DraftRead.buildOn_projects (projects_left r.union r.labels) pb r.left bc.left
    exact ⟨_, ab, (outer_iff ab bc pl pr (fun e => by rw [r.union.events, bc.union.events]) absorb).mpr r⟩

/-- Preservation of false at the full middle support suffices by
index monotonicity. There is no disjointness requirement. -/
theorem DraftRead.assoc_strict_middle (strict : a.EquivOn (B.transform B.support .ff) .ff) :
    (∃ AB, a.SeqOn AB A B ∧ a.SeqOn P AB C) ↔
      (∃ BC, a.SeqOn BC B C ∧ a.SeqOn P A BC) := by
  have absorb (wa : a.LawsOn A) (wb : a.LawsOn B) : a.Absorbs P A B C := by
    intro e _ _ _ w dom extra
    right
    apply wa.mono _ _ w dom extra
    intro v dv h
    exact (strict v dv).mp (wb.index _ _ (fun _ _ he => he) .ff v dv h)
  constructor
  · rintro ⟨_, ab, l⟩
    exact (DraftRead.SeqOn.assoc_right_iff ab l).mpr (absorb ab.left ab.right)
  · rintro ⟨_, bc, r⟩
    exact (DraftRead.SeqOn.assoc_left_iff bc r).mpr (absorb r.left bc.left)

/-! ## Rebracketing inside a context -/

/-- A context may inspect every field. It must tolerate changes
to κ outside worlds enabling all names of the first operand.
Neither binary judgment is restricted to those worlds. -/
theorem DraftRead.assoc_enabled_context (K : Model → Prop)
    (closed : ∀ (M : Model) (k : Event → Formula), K M → a.LawsOn { M with pre := k } →
      (∀ w, a.InDomain w → (∀ d ∈ A.events, (A.pre d).Holds w) →
        ∀ e, (M.pre e).Holds w ↔ (k e).Holds w) → K { M with pre := k }) :
    (∃ M L, K M ∧ a.SeqOn L A B ∧ a.SeqOn M L C) ↔
      (∃ M R, K M ∧ a.SeqOn R B C ∧ a.SeqOn M A R) := by
  have rebuild {M N U V : Model} (km : K M) (law : a.LawsOn M)
      (pu : Projects M U) (pv : Projects M V) (s : a.SeqOn N U V)
      (cover : ∀ e, e ∈ M.events ↔ e ∈ U.events ∨ e ∈ V.events)
      (tr : ∀ D p, a.EquivOn (M.transform D p) (N.transform D p))
      (term : a.EquivOn M.termination N.termination)
      (pre : ∀ w, a.InDomain w → (∀ d ∈ A.events, (A.pre d).Holds w) →
        ∀ e ∈ M.events, (M.pre e).Holds w ↔ (DraftRead.seqCondition M U V e).Holds w) :
      ∃ Q, K Q ∧ a.SeqOn Q U V := by
    let k := fun e => if e ∈ M.events then DraftRead.seqCondition M U V e else .ff
    let Q := { M with pre := k }
    have un := union_of_cover pu pv cover
    have step : a.SeqOn Q U V :=
      ⟨s.left, s.right, ⟨un.events, un.left, un.right⟩, ⟨pu.label, pv.label⟩,
        fun _ no => ite_eq_right no, fun e he w _ => by
          change (k e).Holds w ↔ (DraftRead.seqCondition M U V e).Holds w
          rw [show k e = _ from ite_eq_left he],
        fun D p w dom => (tr D p w dom).trans (s.transform D p w dom),
        fun w dom => (term w dom).trans (s.termination w dom)⟩
    refine ⟨Q, closed M k km step.lawsOn ?_, step⟩
    intro w dom enabled e
    by_cases he : e ∈ M.events
    · simpa only [k, ite_eq_left he] using pre w dom enabled e he
    · simp only [k, ite_eq_right he, law.outside e he]
  constructor
  · rintro ⟨M, L, km, ab, l⟩
    have pl := projects_left l.union l.labels
    have pa := projects_trans pl (projects_left ab.union ab.labels)
    have pb := projects_trans pl (projects_right ab.union ab.labels)
    obtain ⟨bc, pr⟩ := DraftRead.buildOn_projects pb (projects_right l.union l.labels) ab.right l.right
    have r := (DraftRead.buildOn_projects pa pr ab.left bc.lawsOn).1
    have cover (e : Event) : e ∈ M.events ↔ e ∈ A.events ∨ e ∈ B.events ∨ e ∈ C.events := by
      rw [l.union.events, ab.union.events, or_assoc]
    obtain ⟨tr, term⟩ := ab.rebracket_effects l bc r
    obtain ⟨Q, kq, step⟩ := rebuild km l.lawsOn pa pr r (fun e => by rw [cover, bc.union.events])
      tr term (by
        intro w dom enabled e he
        have eq := (DraftRead.SeqOn.pre_assoc_at_iff ab bc pl pr cover dom).mpr
          (fun d hd _ _ _ => .inl (enabled d hd)) e he
        exact (l.pre e he w dom).trans eq)
    exact ⟨Q, _, kq, bc, step⟩
  · rintro ⟨M, R, km, bc, r⟩
    have pr := projects_right r.union r.labels
    have pb := projects_trans pr (projects_left bc.union bc.labels)
    have pc := projects_trans pr (projects_right bc.union bc.labels)
    obtain ⟨ab, pl⟩ := DraftRead.buildOn_projects (projects_left r.union r.labels) pb r.left bc.left
    have l := (DraftRead.buildOn_projects pl pc ab.lawsOn bc.right).1
    have cover (e : Event) : e ∈ M.events ↔ e ∈ A.events ∨ e ∈ B.events ∨ e ∈ C.events := by
      rw [r.union.events, bc.union.events]
    obtain ⟨tr, term⟩ := ab.rebracket_effects l bc r
    obtain ⟨Q, kq, step⟩ := rebuild km r.lawsOn pl pc l
      (fun e => by rw [cover, ab.union.events, or_assoc])
      (fun D p w dom => (tr D p w dom).symm) (fun w dom => (term w dom).symm) (by
        intro w dom enabled e he
        have eq := (DraftRead.SeqOn.pre_assoc_at_iff ab bc pl pr cover dom).mpr
          (fun d hd _ _ _ => .inl (enabled d hd)) e he
        exact (r.pre e he w dom).trans eq.symm)
    exact ⟨Q, _, kq, ab, step⟩

/-! ## Separate interpretation extending S3 to all names -/

/-- If A and B both preserve false at the empty index, the same
absorption test suffices for total S3. Strictness at the full
middle support is one way to obtain the last two hypotheses. -/
theorem DraftRead.assoc_total
    (emptyA : a.EquivOn (A.transform (fun _ => False) .ff) .ff)
    (emptyB : a.EquivOn (B.transform (fun _ => False) .ff) .ff)
    (absorb : a.Absorbs P A B C) :
    (∃ AB, a.SeqTotal AB A B ∧ a.SeqTotal P AB C) ↔
      (∃ BC, a.SeqTotal BC B C ∧ a.SeqTotal P A BC) := by
  constructor
  · rintro ⟨_, ⟨ab, _⟩, ⟨l, _⟩⟩
    obtain ⟨_, bc, r⟩ := (DraftRead.SeqOn.assoc_right_iff ab l).mpr absorb
    exact ⟨_, ⟨bc, bc.all_names_iff.mpr emptyB⟩, ⟨r, r.all_names_iff.mpr emptyA⟩⟩
  · rintro ⟨_, ⟨bc, _⟩, ⟨r, _⟩⟩
    obtain ⟨M, ab, l⟩ := (DraftRead.SeqOn.assoc_left_iff bc r).mpr absorb
    refine ⟨M, ⟨ab, ab.all_names_iff.mpr emptyA⟩, ⟨l, l.all_names_iff.mpr ?_⟩⟩
    intro w dom
    rw [ab.transform _ _ w dom, seqFamily, Function.comp_apply,
      ab.left.transport (C := fun _ => False) (D := fun _ => False) (fun _ _ => Iff.rfl) emptyB w dom,
      emptyA w dom]

end Silmaril.Proofs.Semantics.PwT
