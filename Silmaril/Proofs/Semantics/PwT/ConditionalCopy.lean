module

public import Silmaril.Semantics.PwT.ConditionalCopy.Defs
public import Silmaril.Semantics.PwT.SelectedCopy.Thms
public import Silmaril.Semantics.PwT.Copy.Thms

public section

namespace Silmaril.Proofs.Semantics.PwT
open Silmaril.Semantics Silmaril.Semantics.PwT

/-! ## Conditional rule -/

/-- On the union, missing arms contribute false even though preconditions
outside a model's support are true. -/
theorem Branch.pre_on {P A B : Model} {g : Formula} (h : Branch P A B g)
    {e : Event} (he : e ∈ P.events) (w : World) :
    (P.pre e).Holds w ↔
      (g.Holds w ∧ e ∈ A.events ∧ (A.pre e).Holds w) ∨
      (¬ g.Holds w ∧ e ∈ B.events ∧ (B.pre e).Holds w) := by
  have mem := (h.union.events e).mp he
  rw [h.pre e w]
  by_cases l : e ∈ A.events <;> by_cases r : e ∈ B.events <;> simp [ifPre, l, r] at *

/-- For a guard without event registers I3–I5 are well formed on any
compatible carrier. No disjointness or chosen cross order is required. -/
theorem buildBranch_iff {P A B : Model} (a : A.WF) (b : B.WF)
    {g : Formula} (fresh : g.usedERegs = []) :
    Branch (buildBranch P A B g) A B g ↔ Union P A B ∧ LabelUnion P A B := by
  constructor
  · intro h; exact ⟨⟨h.union.events, h.union.left, h.union.right⟩, ⟨h.labels.left, h.labels.right⟩⟩
  · rintro ⟨u, l⟩
    let Q := buildBranch P A B g
    have left : ∀ e ∈ A.events, e ∈ Q.events := fun e h => (u.events e).mpr (.inl h)
    have right : ∀ e ∈ B.events, e ∈ Q.events := fun e h => (u.events e).mpr (.inr h)
    refine ⟨⟨u.events, u.left, u.right⟩, ⟨l.left, l.right⟩, fun _ _ => Iff.rfl,
      fun _ _ _ => Iff.rfl, fun _ => Iff.rfl, ?_⟩
    change Q.WF
    constructor
    · refine ⟨fun D => pt_choose g (a.family.pt D) (b.family.pt D), ?_⟩
      intro C D sub p w
      have la := a.family.mono C D (fun e hc he => sub e hc (left e he)) p w
      have rb := b.family.mono C D (fun e hc he => sub e hc (right e he)) p w
      by_cases hg : g.Holds w <;> simp [Q, buildBranch, choose, hg] <;> assumption
    · intro D p hc
      obtain ⟨w, agree, hw⟩ := (consistent_iff Q _).mp hc
      by_cases hg : g.Holds w
      · apply reflects_in a left l.left D p
        exact (consistent_iff Q _).mpr ⟨w, agree, by simpa [Q, buildBranch, choose, hg] using hw⟩
      · apply reflects_in b right l.right D p
        exact (consistent_iff Q _).mpr ⟨w, agree, by simpa [Q, buildBranch, choose, hg] using hw⟩
    · intro e he v D p w
      have la := a.external e (fun h => he (left e h)) v D p w
      have rb := b.external e (fun h => he (right e h)) v D p w
      have stable : g.Holds (w.setEReg e v) ↔ g.Holds w := by
        simp [Formula.Holds, eval_noERegs g fresh]
      simp only [Formula.Holds, eval_substERegVal] at la rb ⊢
      change (choose g _ _ p).Holds (w.setEReg e v) ↔ (choose g _ _ _).Holds w
      by_cases hg : g.Holds w <;> simp [choose, stable, hg] <;> assumption
    · intro w
      have la := a.family.mono A.support Q.support (fun e h _ => left e h) .tt w
      have rb := b.family.mono B.support Q.support (fun e h _ => right e h) .tt w
      change ((g.conj _).disj (g.neg.conj _)).Holds w → (choose g _ _ _).Holds w
      by_cases hg : g.Holds w
      · simpa [choose, hg] using fun h => la (a.term w h)
      · simpa [choose, hg] using fun h => rb (b.term w h)
    · intro e he w
      have na : e ∉ A.events := fun h => he (left e h)
      have nb : e ∉ B.events := fun h => he (right e h)
      simp [Q, buildBranch, ifPre, na, nb]

/-! ## Two relaxed writes -/

theorem conditionalCopy_iff (α : ThreadId) (r : Reg) (x y : Loc) (i k : Value) (P : Model) :
    Denotes α (conditionalCopy r x y i k) P ↔
      Nonempty (ConditionalCopy α r x y i k (.neg (.eqEE (.reg r) (.val 0))) P) := by
  constructor
  · intro h
    cases h with
    | seq a b outer =>
      cases a with
      | write init =>
        cases b with
        | seq l s inner =>
          cases l with
          | read rd =>
            cases s with
            | ite a b br =>
              cases a with
              | write wa =>
                cases b with
                | write wb => exact ⟨⟨_, _, _, _, _, _, _, _, _, _, _, init, rd, wa, wb, br, inner, outer⟩⟩
  · rintro ⟨c⟩
    exact .seq (.write c.writeInit) (.seq (.read c.read)
      (.ite (.write c.copy) (.write c.constant) c.branch) c.inner) c.outer

variable {α : ThreadId} {r : Reg} {x y : Loc} {i k : Value} {g : Formula} {P : Model}

private theorem store_label (c : ConditionalCopy α r x y i k g P) {e : Event}
    (he : e ∈ c.stores.events) : ∃ v, c.stores.label e = ⟨.store .plain .relaxed y v, α⟩ := by
  rcases (c.branch.union.events e).mp he with l | h
  · exact ⟨_, (c.branch.labels.left e l).trans (c.copy.label e l)⟩
  · exact ⟨_, (c.branch.labels.right e h).trans (c.constant.label e h)⟩

/-- W3 in each arm (or true preconditions for skip) and guard freshness
suffice for invariance of the entire I3 formula. -/
theorem Branch.pre_invariant {T A B : Model} (br : Branch T A B g) (fresh : g.usedERegs = [])
    {e : Event} (he : e ∈ T.events) (d : Event) (z : Value)
    (left : ((A.pre e).substERegVal d z).Equiv (A.pre e))
    (right : ((B.pre e).substERegVal d z).Equiv (B.pre e)) :
    ((T.pre e).substERegVal d z).Equiv (T.pre e) := by
  intro w
  have stable (p : Formula) (inv : (p.substERegVal d z).Equiv p) :
      p.Holds (w.setEReg d z) ↔ p.Holds w := by
    simpa [Formula.Holds] using inv w
  have guard : g.Holds (w.setEReg d z) ↔ g.Holds w := by
    simp [Formula.Holds, eval_noERegs g fresh]
  rw [Formula.Holds, eval_substERegVal]
  change (T.pre e).Holds (w.setEReg d z) ↔ _
  rw [Branch.pre_on br he, Branch.pre_on br he, guard,
    stable _ left, stable _ right]

/-- I5 and W5 terminate exactly when some I3 precondition holds.
This uses two WRITE arms, including possibly empty ones. -/
theorem ConditionalCopy.termination (c : ConditionalCopy α r x y i k g P) (w : World) :
    c.stores.termination.Holds w ↔ ∃ e ∈ c.stores.events, (c.stores.pre e).Holds w := by
  have enabled (M : Model) : M.enabled.Holds w ↔ ∃ e ∈ M.events, (M.pre e).Holds w := by
    simp [Model.enabled, holds_disjList]
  rw [c.branch.termination w, holds_disj, holds_conj, holds_conj, holds_neg,
    c.copy.termination w, c.constant.termination w, enabled, enabled]
  constructor
  · rintro (⟨hg, e, he, h⟩ | ⟨hg, e, he, h⟩)
    · have mem := (c.branch.union.events e).mpr (.inl he)
      exact ⟨e, mem, (Branch.pre_on c.branch mem w).mpr (.inl ⟨hg, he, h⟩)⟩
    · have mem := (c.branch.union.events e).mpr (.inr he)
      exact ⟨e, mem, (Branch.pre_on c.branch mem w).mpr (.inr ⟨hg, he, h⟩)⟩
  · rintro ⟨e, he, h⟩
    rcases (Branch.pre_on c.branch he w).mp h with ⟨hg, l, p⟩ | ⟨hg, l, p⟩
    · exact .inl ⟨hg, e, l, p⟩
    · exact .inr ⟨hg, e, l, p⟩

/-- Shared S3/S5 calculation for an initialized relaxed read and a
suffix labelled entirely by relaxed stores to y. The suffix may be empty.
S5 uses full support and leaves the read's event register free. -/
theorem initialized_stores_complete_iff {I R T L : Model} {initial loaded : Event → Value}
    {guards : Event → Formula} (wi : Write I α x (.val i) .relaxed initial)
    (rd : Read R α r .relaxed x loaded guards) (inner : Seq L R T) (outer : Seq P I L)
    (distinct : x ≠ y)
    (labels : ∀ e ∈ T.events, ∃ v, T.label e = ⟨.store .plain .relaxed y v, α⟩)
    (inv : ∀ e ∈ T.events, ∀ d ∈ R.events, ∀ z, ((T.pre e).substERegVal d z).Equiv (T.pre e)) :
    P.Complete ↔ I.Complete ∧
      (∀ w d, d ∈ R.events → (guards d).Holds (afterInit w x i) → loaded d = w.ereg d →
        T.termination.Holds ((afterInit w x i).setReg r (w.ereg d))) ∧
      (∀ d ∈ R.events, ∀ w, (R.pre d).Holds (afterInit w x i)) ∧
      (∀ e ∈ T.events, ∀ w d, d ∈ R.events → (guards d).Holds (afterInit w x i) →
        ∀ z, loaded d = z ∨ (¬ P.dep d e ∧ i = z) →
          (T.pre e).Holds ((afterInit w x i).setReg r z)) := by
  have init_transform (init : I.Complete)
      (D : EventSet) (p : Formula) (w : World) :
      (I.transform D p).Holds w ↔ p.Holds (afterInit w x i) := by
    have enabled := (wi.termination w).mp (init.term w)
    rw [wi.transform D p w]
    unfold Formula.Holds at enabled ⊢
    simp [writePT, enabled, afterInit, Expr.eval]

  have term_at (init : I.Complete)
      (w : World) {d : Event} (hd : d ∈ R.events) (active : (guards d).Holds (afterInit w x i)) :
      P.termination.Holds w ↔ (loaded d = w.ereg d →
        T.termination.Holds ((afterInit w x i).setReg r (w.ereg d))) := by
    rw [outer.termination w, seqTerm, holds_conj, init_transform init, inner.termination,
      seqTerm, holds_conj, read_selected rd _ _ _ hd active]
    have dep : R.support d := hd
    simp only [init.term w, read_terminates rd _, true_and, dep, not_true_eq_false, false_and, or_false]
    simp [afterInit, World.setQ, World.setLoc]

  have pair := projects_right outer.union outer.labels
  have load := projects_left inner.union inner.labels
  have stores := projects_right inner.union inner.labels
  have separate (d : Event) (hd : d ∈ R.events) : d ∉ T.events := by
    intro hs
    obtain ⟨v, lab⟩ := labels _ hs
    have clash := (load.label d hd).symm.trans (stores.label d hs)
    simp [rd.label d hd, lab] at clash
  have disj (e : Event) (he : e ∈ L.events) : e ∉ I.events := by
    intro hi
    have clash := (outer.labels.left e hi).symm.trans (pair.label e he)
    rw [wi.label e hi] at clash
    rcases (inner.union.events e).mp he with hd | hs
    · simp [load.label e hd, rd.label e hd] at clash
    · obtain ⟨v, lab⟩ := labels _ hs
      simp [stores.label e hs, lab, distinct] at clash
  have initPre (e : Event) (he : e ∈ I.events) : (P.pre e).Equiv (I.pre e) := by
    have absent : e ∉ L.events := fun h => disj e h he
    simpa [seqPre, he, absent] using outer.pre e
  have pairPre (init : I.Complete) (e : Event) (he : e ∈ L.events) (w : World) :
      (P.pre e).Holds w ↔ (L.pre e).Holds (afterInit w x i) := by
    rw [outer.pre e w]
    simp [seqPre, he, disj e he, init_transform init]
  have loadPre (init : I.Complete) (d : Event) (hd : d ∈ R.events) (w : World) :
      (P.pre d).Holds w ↔ (R.pre d).Holds (afterInit w x i) := by
    rw [pairPre init d (load.sub d hd), inner.pre d]
    simp [seqPre, hd, separate d hd]
  have storePre (init : I.Complete) (e : Event) (he : e ∈ T.events) :
      (P.pre e).Tautology ↔ ∀ w d, d ∈ R.events → (guards d).Holds (afterInit w x i) →
        ∀ z, loaded d = z ∨ (¬ P.dep d e ∧ i = z) →
          (T.pre e).Holds ((afterInit w x i).setReg r z) := by
    rw [← read_afterInit_iff rd i (fun d => P.dep d e) _ (inv e he)]
    apply forall_congr'
    intro w
    obtain ⟨v, lab⟩ := labels _ he
    have nl : e ∉ R.events := fun h => separate e h he
    rw [pairPre init e (stores.sub e he), inner.pre e]
    simp [seqPre, nl, he, stores.label e he, lab, Action.isRead]
    apply family_agree inner.wfLeft.family
    exact fun d hd => (pair.order d (load.sub d hd) e (stores.sub e he)).symm
  constructor
  · intro full
    have init : I.Complete := by
      refine ⟨outer.wfLeft, ?_, ?_⟩
      · exact fun e he w => (initPre e he w).mp (full.pre e ((outer.union.events e).mpr (.inl he)) w)
      · exact fun w => ((holds_conj w _ _).mp ((outer.termination w).mp (full.term w))).1
    refine ⟨init, ?_, ?_, ?_⟩
    · exact fun w _ hd hg => (term_at init w hd hg).mp (full.term w)
    · exact fun d hd w => (loadPre init d hd w).mp (full.pre d (pair.sub d (load.sub d hd)) w)
    · exact fun e he => (storePre init e he).mp (full.pre e (pair.sub e (stores.sub e he)))
  · rintro ⟨init, term, loads, wr⟩
    refine ⟨outer.wf, ?_, ?_⟩
    · intro e he w
      rcases (outer.union.events e).mp he with hi | hp
      · exact (initPre e hi w).mpr (init.pre e hi w)
      rcases (inner.union.events e).mp hp with hl | hs
      · exact (loadPre init e hl w).mpr (loads e hl w)
      · exact (storePre init e hs).mpr (wr e hs) w
    · intro w
      obtain ⟨d, ⟨hd, hg⟩, _⟩ := read_unique rd (afterInit w x i)
      exact (term_at init w hd hg).mpr (term w d hd hg)

/-- Exact even for stronger R3/W3 preconditions. Use the entire I3
formula at the loaded value and, for a missing edge, at the initializer.
S5 at full support additionally requires a nonempty union. -/
theorem ConditionalCopy.complete_iff (c : ConditionalCopy α r x y i k g P)
    (distinct : x ≠ y) (fresh : g.usedERegs = []) :
    P.Complete ↔ c.init.Complete ∧ c.stores.events ≠ [] ∧
      (∀ d ∈ c.load.events, ∀ w, (c.load.pre d).Holds (afterInit w x i)) ∧
      (∀ e ∈ c.stores.events, ∀ w d, d ∈ c.load.events → (c.guard d).Holds (afterInit w x i) →
        ∀ z, c.loaded d = z ∨ (¬ P.dep d e ∧ i = z) →
          (c.stores.pre e).Holds ((afterInit w x i).setReg r z)) := by
  rw [initialized_stores_complete_iff c.writeInit c.read c.inner c.outer distinct
    (fun _ he => store_label c he)
    (fun e he d _ z => Branch.pre_invariant c.branch fresh he d z
      (c.copy.invariant e d z) (c.constant.invariant e d z))]
  constructor
  · rintro ⟨init, term, loads, stores⟩
    let w : World := ⟨fun _ => 0, fun _ => 0, c.loaded, fun _ => false⟩
    obtain ⟨d, ⟨hd, hg⟩, _⟩ := read_unique c.read (afterInit w x i)
    obtain ⟨e, he, _⟩ := (ConditionalCopy.termination c _).mp (term w d hd hg rfl)
    exact ⟨init, List.ne_nil_of_mem he, loads, stores⟩
  · rintro ⟨init, ne, loads, stores⟩
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ ne
    refine ⟨init, ?_, loads, stores⟩
    exact fun w d hd hg hit =>
      (ConditionalCopy.termination c _).mpr ⟨e, he, stores e he w d hd hg _ (.inl hit)⟩

/-- W1 on the selected arm forces a unique destination name in the
whole union. Repetitions of the name in the lists are allowed. -/
theorem ConditionalCopy.unique_store (c : ConditionalCopy α r x y i k g P)
    (distinct : x ≠ y) (fresh : g.usedERegs = []) (full : P.Complete) :
    ∃! e, e ∈ c.stores.events := by
  obtain ⟨_, ne, _, wr⟩ := (ConditionalCopy.complete_iff c distinct fresh).mp full
  let w : World := ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => false⟩
  obtain ⟨d, ⟨hd, hg⟩, _⟩ := read_unique c.read (afterInit w x i)
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ ne
  have hit (f : Event) (hf : f ∈ c.stores.events) :=
    (Branch.pre_on c.branch hf _).mp (wr f hf w d hd hg _ (.inl rfl))
  refine ⟨e, he, fun f hf => ?_⟩
  rcases hit f hf with ⟨g₁, mf, pf⟩ | ⟨g₁, mf, pf⟩ <;>
    rcases hit e he with ⟨g₂, me, pe⟩ | ⟨g₂, me, pe⟩
  · exact c.copy.exclusive f mf e me ⟨_, (holds_conj _ _ _).mpr ⟨pf, pe⟩⟩
  · exact (g₂ g₁).elim
  · exact (g₁ g₂).elim
  · exact c.constant.exclusive f mf e me ⟨_, (holds_conj _ _ _).mpr ⟨pf, pe⟩⟩

/-! ## Guards determined by the loaded register -/

/-- Each selectable name must match the taken arm. Without an edge, the
same write name must also match the arm taken at i, possibly the other arm. -/
theorem ConditionalCopy.selected_necessary (c : ConditionalCopy α r x y i k g P)
    (distinct : x ≠ y) (fresh : g.usedERegs = []) (test : Value → Prop)
    (guard : ∀ w, g.Holds w ↔ test (w.reg r)) (full : P.Complete)
    {d e : Event} (sel : c.Selectable d) (he : e ∈ c.stores.events) :
    c.Matches test e (c.loaded d) ∧ (P.dep d e ∨ c.Matches test e i) := by
  obtain ⟨hd, w, active⟩ := sel
  have stores := ((ConditionalCopy.complete_iff c distinct fresh).mp full).2.2.2 e he w d hd active
  have force (z : Value) (hz : c.loaded d = z ∨ (¬ P.dep d e ∧ i = z)) : c.Matches test e z := by
    have pre := (Branch.pre_on c.branch he _).mp (stores z hz)
    simp only [guard, World.setReg, ↓reduceIte] at pre
    rcases pre with ⟨hg, h, p⟩ | ⟨hg, h, p⟩
    · refine .inl ⟨hg, h, ?_⟩
      simpa [writePre, h, Formula.Holds, Formula.eval, Expr.eval] using c.copy.pre e _ p
    · refine .inr ⟨hg, h, ?_⟩
      simpa [writePre, h, Formula.Holds, Formula.eval, Expr.eval] using c.constant.pre e _ p
  refine ⟨force _ (.inl rfl), ?_⟩
  by_cases dep : P.dep d e
  · exact .inl dep
  · exact .inr (force _ (.inr ⟨dep, rfl⟩))

/-- With weakest R3/W3 preconditions this test is sufficient too.
Neither arm is required to be nonempty separately. -/
theorem ConditionalCopy.complete_iff_values (c : ConditionalCopy α r x y i k g P)
    (distinct : x ≠ y) (fresh : g.usedERegs = []) (test : Value → Prop)
    (guard : ∀ w, g.Holds w ↔ test (w.reg r)) (init : c.init.Complete)
    (loads : ∀ d ∈ c.load.events, (c.load.pre d).Equiv (.q x))
    (copies : ∀ e ∈ c.yes.events, (c.yes.pre e).Equiv (.eqEE (.reg r) (.val (c.copied e))))
    (literals : ∀ e ∈ c.no.events, (c.no.pre e).Equiv (.eqEE (.val k) (.val (c.literal e)))) :
    P.Complete ↔ c.stores.events ≠ [] ∧ ∀ d, c.Selectable d → ∀ e ∈ c.stores.events,
      c.Matches test e (c.loaded d) ∧ (P.dep d e ∨ c.Matches test e i) := by
  constructor
  · intro h
    exact ⟨((ConditionalCopy.complete_iff c distinct fresh).mp h).2.1,
      fun _ sel _ he => ConditionalCopy.selected_necessary c distinct fresh test guard h sel he⟩
  · rintro ⟨ne, h⟩
    apply (ConditionalCopy.complete_iff c distinct fresh).mpr
    refine ⟨init, ne, ?_, ?_⟩
    · intro d hd w
      rw [loads d hd]
      simp [afterInit, World.setQ, World.setLoc, Formula.Holds, Formula.eval]
    · intro e he w d hd active z hz
      obtain ⟨hit, edge⟩ := h d ⟨hd, w, active⟩ e he
      have m : c.Matches test e z := hz.elim (fun eq => eq ▸ hit)
        (fun ⟨no, eq⟩ => eq ▸ edge.resolve_left no)
      rw [Branch.pre_on c.branch he, guard]
      rcases m with ⟨hg, mem, eq⟩ | ⟨hg, mem, eq⟩
      · refine .inl ⟨by simpa [World.setReg] using hg, mem, ?_⟩
        rw [copies e mem]
        simpa [Formula.Holds, Formula.eval, Expr.eval, World.setReg] using eq
      · refine .inr ⟨by simpa [World.setReg] using hg, mem, ?_⟩
        rw [literals e mem]
        simpa [Formula.Holds, Formula.eval, Expr.eval] using eq

/-- A result-label exclusion for the Coq statement. Picking a specific
read name from this conclusion requires uniqueness or a selectability proof. -/
theorem conditionalCopy_observed (distinct : x ≠ y)
    (h : Denotes α (conditionalCopy r x y i k) P) (full : P.Complete)
    {e : Event} {v : Value} (he : e ∈ P.events) (lab : P.label e = ⟨.store .plain .relaxed y v, α⟩) :
    ∃ d ∈ P.events, ∃ u, P.label d = ⟨.load false .relaxed x u, α⟩ ∧
      (if u = 0 then k else u) = v ∧ (P.dep d e ∨ (if i = 0 then k else i) = v) := by
  obtain ⟨c⟩ := (conditionalCopy_iff _ _ _ _ _ _ _).mp h
  have pair := projects_right c.outer.union c.outer.labels
  have rd := projects_trans pair (projects_left c.inner.union c.inner.labels)
  have wr := projects_trans pair (projects_right c.inner.union c.inner.labels)
  have hs : e ∈ c.stores.events := by
    rcases (c.outer.union.events e).mp he with hi | hp
    · simp [c.outer.labels.left e hi, c.writeInit.label e hi, distinct] at lab
    rcases (c.inner.union.events e).mp hp with hl | hs
    · simp [rd.label e hl, c.read.label e hl] at lab
    · exact hs
  have out (z : Value) (m : c.Matches (· ≠ 0) e z) : (if z = 0 then k else z) = v := by
    rcases m with ⟨nz, mem, eq⟩ | ⟨zero, mem, eq⟩
    · rw [ite_eq_right nz, eq]
      simpa [wr.label e hs, c.branch.labels.left e mem, c.copy.label e mem] using lab
    · rw [ite_eq_left (not_not.mp zero), eq]
      simpa [wr.label e hs, c.branch.labels.right e mem, c.constant.label e mem] using lab
  let w : World := ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => false⟩
  obtain ⟨d, ⟨hd, active⟩, _⟩ := read_unique c.read (afterInit w x i)
  obtain ⟨hit, edge⟩ := ConditionalCopy.selected_necessary c distinct rfl (· ≠ 0)
    (by intro t; rw [holds_neg]; simp [Formula.Holds, Formula.eval, Expr.eval]) full ⟨hd, w, active⟩ hs
  exact ⟨d, rd.sub d hd, _, (rd.label d hd).trans (c.read.label d hd), out _ hit, edge.imp_right (out _)⟩

/-! ## Realizing the one-read observation -/

-- When the literal cannot carry the observed label, use an empty WRITE.
-- Its transformer still updates the location and Q, and it does not terminate.
private def literalArm (c : Copy) (k : Value) : Model :=
  optionalLiteral 2 c.thread c.dst k (decide (k = c.stored))

private theorem arm_write (c : Copy) (k : Value) :
    Write (literalArm c k) c.thread c.dst (.val k) .relaxed (fun _ => k) :=
  optionalLiteral_write _ _ _ _ _

private theorem arm_mem (c : Copy) (k : Value) (e : Event) :
    e ∈ (literalArm c k).events ↔ k = c.stored ∧ e = 2 := by
  by_cases h : k = c.stored <;> simp [literalArm, optionalLiteral, h, literalWrites, Model.init, Model.ofNamed]

private theorem realize (c : Copy) (i k : Value) (b : Bool) (distinct : c.src ≠ c.dst)
    (g : Formula) (fresh : g.usedERegs = []) (test : Value → Prop) [DecidablePred test]
    (guard : ∀ w, g.Holds w ↔ test (w.reg c.reg))
    (hit : (if test c.loaded then c.loaded else k) = c.stored)
    (edge : b = true ∨ (if test i then i else k) = c.stored) :
    ∃ P, ∃ h : ConditionalCopy c.thread c.reg c.src c.dst i k g P,
      P.Complete ∧ c.Observes P 1 2 ∧ (P.dep 1 2 ↔ b = true) ∧
      2 ∈ h.yes.events ∧ (2 ∈ h.no.events ↔ k = c.stored) := by
  let A := c.store
  let B := literalArm c k
  let C := buildBranch A A B g
  let L := buildSeq c.load C (Copy.edge b) (Copy.edge_irrefl b) (Copy.edge_trans b)
  let I := literalWrites [0] c.thread c.src i
  let P := buildSeq I L (Copy.edge b) (Copy.edge_irrefl b) (Copy.edge_trans b)
  have wa := Copy.write c
  have wb := arm_write c k
  have ha : A.events = [2] := rfl
  have br : Branch C A B g := by
    apply (buildBranch_iff (write_wf wa) (write_wf wb) fresh).mpr
    refine ⟨⟨?_, ?_, ?_⟩, ⟨fun _ _ => rfl, ?_⟩⟩
    · intro e; simp [arm_mem, ha]; grind
    · simp [A, wa.dep]
    · simp [A, wa.dep, wb.dep]
    · intro e he
      obtain ⟨eq, rfl⟩ := (arm_mem c k e).mp he
      rw [wa.label 2 List.mem_cons_self, wb.label 2 he, eq]
  -- The two sequences have exactly the carriers of the unconditional copy.
  have inner : Seq L c.load C := by
    apply (buildSeq_iff (read_wf (Copy.read c)) br.wf _ _ _).mpr
    exact (buildSeq_iff (read_wf (Copy.read c)) (write_wf wa) _ _ _).mp (Copy.pair_seq c b)
  have init : I.Complete := literal_complete _ _ _ _
  have outer : Seq P I L := by
    apply (buildSeq_iff init.wf inner.wf _ _ _).mpr
    exact (buildSeq_iff init.wf (Copy.pair_seq c b).wf _ _ _).mp (Copy.initialized_seq c i b)
  have order : P.dep 1 2 ↔ b = true := by
    change (c.initialized i b).dep 1 2 ↔ _
    simp [Copy.initialized_dep, Copy.edge]
  have obs := Copy.initialized_observes c i b
  cases literal_store 0 c.thread c.src i with
  | write wi =>
    let h : ConditionalCopy c.thread c.reg c.src c.dst i k g P :=
      ⟨I, c.load, A, B, C, L, _, _, _, _, _, wi, Copy.read c, wa, wb, br, inner, outer⟩
    refine ⟨P, h, ?_, ⟨obs.readMem, obs.writeMem, obs.readLabel, obs.writeLabel, obs.onlyRead⟩,
      order, List.mem_cons_self, by simp [h, B, arm_mem]⟩
    have matchVal (z : Value) (eq : (if test z then z else k) = c.stored) : h.Matches test 2 z := by
      by_cases t : test z
      · exact .inl ⟨t, List.mem_cons_self, by simpa [t] using eq⟩
      · exact .inr ⟨t, (arm_mem _ _ _).mpr ⟨by simpa [t] using eq, rfl⟩, rfl⟩
    apply (ConditionalCopy.complete_iff_values h distinct fresh test guard init ?_ ?_ ?_).mpr
    · refine ⟨by change [2] ≠ []; decide, ?_⟩
      intro d sel e he
      have dr : d = 1 := List.mem_singleton.mp sel.1
      have ew : e = 2 := List.mem_singleton.mp he
      subst d; subst e
      exact ⟨matchVal _ hit, edge.imp order.mpr (matchVal _)⟩
    · intro d hd; rw [List.mem_singleton.mp hd]; exact fun _ => Iff.rfl
    · intro e he; rw [List.mem_singleton.mp he]; exact fun _ => Iff.rfl
    · intro e he w
      obtain ⟨eq, _⟩ := (arm_mem c k e).mp he
      simp [h, B, literalArm, optionalLiteral, eq, literalWrites, Model.ofNamed, Formula.Holds, Formula.eval, Expr.eval, Formula.tt]

/-- Exact existence for a single observed read name and the Coq register
conditional. The edge flag refers only to this read and destination write. -/
theorem Copy.conditional_possible_iff (c : Copy) (i k : Value) (b : Bool) (distinct : c.src ≠ c.dst) :
    (∃ (P : Model) (d e : Event), Denotes c.thread (conditionalCopy c.reg c.src c.dst i k) P ∧
      P.Complete ∧ c.Observes P d e ∧ (P.dep d e ↔ b = true)) ↔
      (if c.loaded = 0 then k else c.loaded) = c.stored ∧
        (b = true ∨ (if i = 0 then k else i) = c.stored) := by
  constructor
  · rintro ⟨P, d, e, h, full, obs, edge⟩
    obtain ⟨f, hf, u, lab, hit, dep⟩ := conditionalCopy_observed distinct h full obs.writeMem obs.writeLabel
    have eq := obs.onlyRead f hf (by simp [lab, Action.isRead])
    subst f
    have val : c.loaded = u := by simpa [obs.readLabel, Copy.readLabel] using lab
    exact ⟨val ▸ hit, dep.imp_left edge.mp⟩
  · rintro ⟨hit, dep⟩
    obtain ⟨P, h, full, obs, order, _⟩ := realize c i k b distinct (.neg (.eqEE (.reg c.reg) (.val 0)))
      rfl (· ≠ 0) (by intro w; rw [holds_neg]; simp [Formula.Holds, Formula.eval, Expr.eval])
      (by simpa using hit) (by simpa using dep)
    exact ⟨P, 1, 2, (conditionalCopy_iff _ _ _ _ _ _ _).mpr ⟨h⟩, full, obs, order⟩

/-- §4.6's equality-to-one guard at the formula level, under Coq's
READ/WRITE/SEQ rules. Name 2 coalesces for any read or initializer value. -/
theorem Copy.eq_one_coalesces (c : Copy) (i : Value) (distinct : c.src ≠ c.dst) (one : c.stored = 1) :
    ∃ P, ∃ h : ConditionalCopy c.thread c.reg c.src c.dst i 1 (.eqEE (.reg c.reg) (.val 1)) P,
      P.Complete ∧ c.Observes P 1 2 ∧ ¬ P.dep 1 2 ∧ 2 ∈ h.yes.events ∧ 2 ∈ h.no.events := by
  have eq (z : Value) : (if z = 1 then z else 1) = c.stored := by split <;> grind
  obtain ⟨P, h, full, obs, dep, a, b⟩ := realize c i 1 false distinct (.eqEE (.reg c.reg) (.val 1))
    rfl (· = 1) (by simp [Formula.Holds, Formula.eval, Expr.eval]) (eq _) (.inr (eq _))
  exact ⟨P, h, full, obs, by simp [dep], a, b.mpr one.symm⟩

/-- The concrete §4.6 branch can itself be the complete literal-write
model, including its transformer at every index and its termination. -/
theorem Copy.eq_one_branch (c : Copy) (one : c.stored = 1) :
    Branch (literalWrites [2] c.thread c.dst 1) c.store (literalWrites [2] c.thread c.dst 1)
      (.eqEE (.reg c.reg) (.val 1)) := by
  let B := literalWrites [2] c.thread c.dst 1
  let g := Formula.eqEE (.reg c.reg) (.val 1)
  have cg : c.guard = g := by simp [Copy.guard, g, one]
  have l : c.store.events = [2] := rfl
  have t : B.events = [2] := rfl
  change Branch B c.store B g
  refine ⟨⟨by simp [l, t], ?_, ?_⟩, ⟨?_, fun _ _ => rfl⟩, ?_, ?_, ?_, (literal_complete _ _ _ _).wf⟩
  · simp [l, (Copy.write c).dep, dep_irrefl]
  · exact fun d e => ⟨fun h => h.2.2, fun h => ⟨(dep_support _ h).1, (dep_support _ h).2, h⟩⟩
  · intro e he; rw [List.mem_singleton.mp he]
    simp [B, literalWrites, ofNamed_label, Copy.store, Copy.writeLabel, one]
  · intro e w
    by_cases mem : e = 2 <;> by_cases hg : g.Holds w <;>
      simp [B, literalWrites, Copy.store, Model.ofNamed, ifPre, cg, mem, hg]
  · intro D p w
    by_cases hg : g.Holds w
    · have val : w.reg c.reg = 1 := by simpa [g, Formula.Holds, Formula.eval, Expr.eval] using hg
      simp [choose, hg]
      change (writePT c.dst (.val 1) .tt p).Holds w ↔ (writePT c.dst (.reg c.reg) c.guard p).Holds w
      unfold Formula.Holds at hg ⊢
      simp [writePT, cg, hg, Formula.tt, Formula.eval, Expr.eval, World.setQ, val]
    · simp [choose, hg]
  · intro w
    change Formula.tt.Holds w ↔ ((g.conj c.guard).disj (g.neg.conj .tt)).Holds w
    by_cases hg : g.Holds w <;> simp [cg, hg]

end Silmaril.Proofs.Semantics.PwT
