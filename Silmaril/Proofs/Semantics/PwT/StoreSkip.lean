module

public import Silmaril.Semantics.PwT.StoreSkip.Defs
public import Silmaril.Semantics.PwT.ConditionalCopy.Thms

public section

namespace Silmaril.Proofs.Semantics.PwT
open Silmaril.Semantics Silmaril.Semantics.PwT

/-! ## The skip arm -/

/-- I3 retains the guard at each event of A. I5 permits termination
on the skip path regardless of A's termination. -/
theorem Branch.skip_right {T A B : Model} {g : Formula} (br : Branch T A B g) (sk : Skip B) :
    (∀ e, e ∈ T.events ↔ e ∈ A.events) ∧
    (∀ e ∈ A.events, (T.pre e).Equiv (g.conj (A.pre e))) ∧
    (∀ w, T.termination.Holds w ↔ (g.Holds w → A.termination.Holds w)) := by
  refine ⟨fun e => by simp [br.union.events, sk.events], ?_, ?_⟩
  · intro e he w
    simp [Branch.pre_on br ((br.union.events e).mpr (.inl he)), sk.events, he]
  · intro w
    rw [br.termination w, holds_disj, holds_conj, holds_conj, holds_neg, sk.termination w]
    by_cases t : g.Holds w <;> simp [t]

/-- The untaken store leaves the postcondition unchanged. The taken
arm retains its full transformer even if its event list is empty. -/
theorem Branch.transform_skip {T A B : Model} {g : Formula} (br : Branch T A B g)
    (sk : Skip B) (D : EventSet) (p : Formula) :
    (T.transform D p).Equiv ((g.conj (A.transform D p)).disj (g.neg.conj p)) := by
  intro w
  simp [br.transform D p w, choose, sk.transform D p w]

theorem storeSkip_iff (α : ThreadId) (r : Reg) (x y : Loc) (i k : Value) (P : Model) :
    Denotes α (storeSkip r x y i k) P ↔
      Nonempty (StoreSkip α r x y i k (.neg (.eqEE (.reg r) (.val 0))) P) := by
  constructor
  · intro h
    cases h with
    | seq a b outer =>
      cases a with
      | write wi =>
        cases b with
        | seq l s inner =>
          cases l with
          | read rd =>
            cases s with
            | ite a b br =>
              cases a with
              | write wr =>
                cases b with
                | skip sk => exact ⟨⟨_, _, _, _, _, _, _, _, _, _, wi, rd, wr, sk, br, inner, outer⟩⟩
  · rintro ⟨h⟩
    exact .seq (.write h.writeInit) (.seq (.read h.read)
      (.ite (.write h.write) (.skip h.empty) h.branch) h.inner) h.outer

variable {α : ThreadId} {r : Reg} {x y : Loc} {i k : Value} {g : Formula} {P : Model}

/-- Coq's `write_sat` forces the literal value even in an incomplete derivation. At
distinct locations only the conditional store can have this label. -/
theorem StoreSkip.destination (h : StoreSkip α r x y i k g P) (distinct : x ≠ y) (e : Event) (v : Value) :
    e ∈ P.events ∧ P.label e = ⟨.store .plain .relaxed y v, α⟩ ↔ e ∈ h.store.events ∧ v = k := by
  have pair := projects_right h.outer.union h.outer.labels
  have rd := projects_trans pair (projects_left h.inner.union h.inner.labels)
  have br := projects_trans pair (projects_right h.inner.union h.inner.labels)
  have wr := projects_trans br (projects_left h.branch.union h.branch.labels)
  have label (he : e ∈ h.store.events) : P.label e = ⟨.store .plain .relaxed y k, α⟩ := by
    obtain ⟨w, eq⟩ := h.write.possible e he
    have val : k = h.stored e := by simpa [Formula.Holds, Formula.eval, Expr.eval] using eq
    rw [wr.label e he, h.write.label e he, ← val]
  constructor
  · rintro ⟨he, lab⟩
    rcases (h.outer.union.events e).mp he with hi | hp
    · simp [h.outer.labels.left e hi, h.writeInit.label e hi, distinct] at lab
    rcases (h.inner.union.events e).mp hp with hl | hs
    · simp [rd.label e hl, h.read.label e hl] at lab
    have mem := ((Branch.skip_right h.branch h.empty).1 e).mp hs
    exact ⟨mem, by simpa [label mem] using lab.symm⟩
  · rintro ⟨he, rfl⟩; exact ⟨wr.sub e he, label he⟩

/-- Exact for arbitrary read and write preconditions. An empty WRITE
forces the guard false at the loaded value only. No initializer test
is imposed by S5, whose index includes all the read names. -/
theorem StoreSkip.complete_iff (h : StoreSkip α r x y i k g P)
    (distinct : x ≠ y) (fresh : g.usedERegs = []) :
    P.Complete ↔ h.init.Complete ∧
      (∀ d ∈ h.load.events, ∀ w, (h.load.pre d).Holds (afterInit w x i)) ∧
      (∀ e ∈ h.store.events, ∀ w d, d ∈ h.load.events → (h.guard d).Holds (afterInit w x i) →
        ∀ z, h.loaded d = z ∨ (¬ P.dep d e ∧ i = z) →
          (g.conj (h.store.pre e)).Holds ((afterInit w x i).setReg r z)) ∧
      (h.store.events = [] → ∀ w d, d ∈ h.load.events → (h.guard d).Holds (afterInit w x i) →
        ¬ g.Holds ((afterInit w x i).setReg r (h.loaded d))) := by
  obtain ⟨mem, pre, term⟩ := Branch.skip_right h.branch h.empty
  have labels (e : Event) (he : e ∈ h.suffix.events) :=
    (h.branch.labels.left e ((mem e).mp he)).trans (h.write.label e ((mem e).mp he))
  have stable (e d : Event) (z : Value) : ((h.skip.pre e).substERegVal d z).Equiv (h.skip.pre e) := by
    intro w
    rw [pt_respects (pt_substERegVal d z) (h.empty.pre e) w, h.empty.pre e w]
    rfl
  rw [initialized_stores_complete_iff h.writeInit h.read h.inner h.outer distinct
    (fun e he => ⟨_, labels e he⟩)
    (fun e he d _ z => Branch.pre_invariant h.branch fresh he d z (h.write.invariant e d z) (stable e d z))]
  constructor
  · rintro ⟨init, endAt, loads, stores⟩
    refine ⟨init, loads, ?_, ?_⟩
    · exact fun e he w d hd hg z hz =>
        (pre e he _).mp (stores e ((mem e).mpr he) w d hd hg z hz)
    · intro empty w d hd hg taken
      -- Change only the event register so R4's antecedent is true.
      let u := w.setEReg d (h.loaded d)
      have active : (h.guard d).Holds (afterInit u x i) := by
        change (h.guard d).eval ((afterInit w x i).setEReg d (h.loaded d)) = true
        rwa [eval_noERegs _ (h.read.noERegs d)]
      have value : u.ereg d = h.loaded d := by simp [u, World.setEReg]
      have hit := (term _).mp (endAt u d hd active value.symm)
      rw [value] at hit
      have take : g.Holds ((afterInit u x i).setReg r (h.loaded d)) := by
        change g.eval (((afterInit w x i).setReg r (h.loaded d)).setEReg d (h.loaded d)) = true
        rwa [eval_noERegs _ fresh]
      have enabled := (h.write.termination _).mp (hit take)
      simp [Model.enabled, empty] at enabled
  · rintro ⟨init, loads, stores, absent⟩
    refine ⟨init, ?_, loads, ?_⟩
    · intro w d hd hg hit
      apply (term _).mpr
      intro take
      by_cases empty : h.store.events = []
      · exact (absent empty w d hd hg (hit.symm ▸ take)).elim
      obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ empty
      apply (h.write.termination _).mpr
      exact (holds_disjList _ _).mpr ⟨_, List.mem_map_of_mem he,
        ((holds_conj _ _ _).mp (stores e he w d hd hg _ (.inl hit))).2⟩
    · intro e he w d hd hg z hz
      exact (pre e ((mem e).mp he) _).mpr (stores e ((mem e).mp he) w d hd hg z hz)

/-- A complete result has at most one destination name, counting
repetitions as the same event. -/
theorem StoreSkip.atMostOne (h : StoreSkip α r x y i k g P)
    (distinct : x ≠ y) (fresh : g.usedERegs = []) (full : P.Complete) : AtMostOne h.store := by
  have stores := ((StoreSkip.complete_iff h distinct fresh).mp full).2.2.1
  let w : World := ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => false⟩
  obtain ⟨d, ⟨hd, hg⟩, _⟩ := read_unique h.read (afterInit w x i)
  have enabled (e : Event) (he : e ∈ h.store.events) :=
    ((holds_conj _ _ _).mp (stores e he w d hd hg _ (.inl rfl))).2
  exact fun e he f hf => h.write.exclusive e he f hf
    ⟨_, (holds_conj _ _ _).mpr ⟨enabled e he, enabled f hf⟩⟩

/-- All selectable names must agree on which arm is taken. A missing
edge to a present write requires the initializer to take the store arm. -/
theorem StoreSkip.selected (h : StoreSkip α r x y i k g P) (distinct : x ≠ y)
    (fresh : g.usedERegs = []) (test : Value → Prop) (guard : ∀ w, g.Holds w ↔ test (w.reg r))
    (full : P.Complete) {d : Event} (sel : h.Selectable d) :
    (test (h.loaded d) ↔ h.store.events ≠ []) ∧ ∀ e ∈ h.store.events, P.dep d e ∨ test i := by
  obtain ⟨_, _, stores, absent⟩ := (StoreSkip.complete_iff h distinct fresh).mp full
  obtain ⟨hd, w, hg⟩ := sel
  have take (e : Event) (he : e ∈ h.store.events) (z : Value)
      (hz : h.loaded d = z ∨ (¬ P.dep d e ∧ i = z)) : test z := by
    have pre := ((holds_conj _ _ _).mp (stores e he w d hd hg z hz)).1
    simpa [guard, World.setReg] using pre
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro t empty
    exact absent empty w d hd hg (by simpa [guard, World.setReg] using t)
  · intro ne
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ ne
    exact take e he _ (.inl rfl)
  · intro e he
    by_cases dep : P.dep d e
    · exact .inl dep
    · exact .inr (take e he i (.inr ⟨dep, rfl⟩))

/-- With a complete initializer and weakest on-support R3/W3, the
selectability and edge conditions also suffice. -/
theorem StoreSkip.complete_iff_test (h : StoreSkip α r x y i k g P) (distinct : x ≠ y)
    (fresh : g.usedERegs = []) (test : Value → Prop) (guard : ∀ w, g.Holds w ↔ test (w.reg r))
    (init : h.init.Complete) (loads : ∀ d ∈ h.load.events, (h.load.pre d).Equiv (.q x))
    (stores : ∀ e ∈ h.store.events, (h.store.pre e).Tautology) :
    P.Complete ↔ ∀ d, h.Selectable d →
      (test (h.loaded d) ↔ h.store.events ≠ []) ∧ ∀ e ∈ h.store.events, P.dep d e ∨ test i := by
  constructor
  · exact fun full _ sel => StoreSkip.selected h distinct fresh test guard full sel
  · intro htest
    apply (StoreSkip.complete_iff h distinct fresh).mpr
    refine ⟨init, ?_, ?_, ?_⟩
    · intro d hd w
      rw [loads d hd]
      simp [afterInit, World.setQ, World.setLoc, Formula.Holds, Formula.eval]
    · intro e he w d hd hg z hz
      obtain ⟨hit, edge⟩ := htest d ⟨hd, w, hg⟩
      have t : test z := hz.elim (fun eq => eq ▸ hit.mpr (List.ne_nil_of_mem he))
        (fun ⟨no, eq⟩ => eq ▸ (edge e he).resolve_left no)
      exact (holds_conj _ _ _).mpr ⟨by simpa [guard, World.setReg] using t, stores e he _⟩
    · intro empty w d hd hg take
      have t : test (h.loaded d) := by simpa [guard, World.setReg] using take
      exact (htest d ⟨hd, w, hg⟩).1.mp t empty

/-! ## Full one-read observations -/

private theorem necessary (c : Copy) (i : Value) (edge : Option Bool) (distinct : c.src ≠ c.dst)
    (h : StoreSkip c.thread c.reg c.src c.dst i c.stored g P) (fresh : g.usedERegs = [])
    (test : Value → Prop) (guard : ∀ w, g.Holds w ↔ test (w.reg c.reg))
    (full : P.Complete) {d : Event} (obs : c.StoreOutcome P d edge) :
    (test c.loaded ↔ edge.isSome) ∧ (edge = some false → test i) := by
  have only : P.label d = c.readLabel ∧ ∀ f ∈ P.events, (P.label f).isRead → f = d := by
    cases edge with
    | none => exact ⟨obs.2.1, obs.2.2.1⟩
    | some b => obtain ⟨_, o, _⟩ := obs; exact ⟨o.readLabel, o.onlyRead⟩
  let w : World := ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => false⟩
  obtain ⟨f, ⟨hf, hg⟩, _⟩ := read_unique h.read (afterInit w c.src i)
  have rd := projects_trans (projects_right h.outer.union h.outer.labels)
    (projects_left h.inner.union h.inner.labels)
  have lab := (rd.label f hf).trans (h.read.label f hf)
  have eq := only.2 f (rd.sub f hf) (by simp [lab, Action.isRead])
  subst f
  have value : c.loaded = h.loaded d := by simpa [only.1, Copy.readLabel] using lab
  obtain ⟨hit, order⟩ := StoreSkip.selected h distinct fresh test guard full ⟨hf, w, hg⟩
  rw [value, hit]
  cases edge with
  | none =>
    have empty : h.store.events = [] := by
      by_contra ne
      obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ ne
      obtain ⟨mem, label⟩ := (StoreSkip.destination h distinct e _).mpr ⟨he, rfl⟩
      exact obs.2.2.2 e mem _ label
    simp [empty]
  | some b =>
    obtain ⟨e, o, dep⟩ := obs
    have mem := ((StoreSkip.destination h distinct e _).mp ⟨o.writeMem, o.writeLabel⟩).1
    refine ⟨by simp [List.ne_nil_of_mem mem], ?_⟩
    intro free
    exact (order e mem).resolve_left (by simp [dep, Option.some.inj free])

/-- Formula-level result for a register test, using Coq READ/SEQ even
when the guard itself is outside the statement syntax. -/
theorem Copy.storeSkip_guard_iff (c : Copy) (i : Value) (edge : Option Bool) (distinct : c.src ≠ c.dst)
    (g : Formula) (fresh : g.usedERegs = []) (test : Value → Prop)
    (guard : ∀ w, g.Holds w ↔ test (w.reg c.reg)) :
    (∃ (P : Model) (d : Event), Nonempty (StoreSkip c.thread c.reg c.src c.dst i c.stored g P) ∧
      P.Complete ∧ c.StoreOutcome P d edge) ↔
      (test c.loaded ↔ edge.isSome) ∧ (edge = some false → test i) := by
  constructor
  · rintro ⟨P, d, ⟨h⟩, full, obs⟩
    exact necessary c i edge distinct h fresh test guard full obs
  rintro ⟨taken, free⟩
  let A := optionalLiteral 2 c.thread c.dst c.stored edge.isSome
  let T := buildBranch A A Model.init g
  let b := edge.getD false
  let join := fun a t => buildSeq a t (Copy.edge b) (Copy.edge_irrefl b) (Copy.edge_trans b)
  let L := join c.load T
  let I := literalWrites [0] c.thread c.src i
  let P := join I L
  have wr : Write A c.thread c.dst (.val c.stored) .relaxed (fun _ => c.stored) :=
    optionalLiteral_write _ _ _ _ _
  have br : Branch T A Model.init g := by
    apply (buildBranch_iff (write_wf wr) (skip_wf skip_init) fresh).mpr
    have seq := seq_init_right (write_wf wr)
    exact ⟨seq.union, seq.labels⟩
  have es : A.events = if edge.isSome then [2] else [] := by cases edge <;> rfl
  have t : T.events = A.events := rfl
  have l : L.events = 1 :: A.events := rfl
  have inner : Seq L c.load T := by
    apply (buildSeq_iff (read_wf (Copy.read c)) br.wf _ _ _).mpr
    have r : c.load.events = [1] := rfl
    cases edge <;> simp [t, es, r, Copy.edge, dep_irrefl]
  have init : I.Complete := literal_complete _ _ _ _
  have outer : Seq P I L := by
    apply (buildSeq_iff init.wf inner.wf _ _ _).mpr
    have a : I.events = [0] := rfl
    refine ⟨?_, by simp [a, Copy.edge, dep_irrefl], ?_⟩
    · cases edge <;> simp [a, l, es]
    · intro d hd e he
      rw [show L = buildSeq c.load T _ _ _ from rfl, buildSeq_dep]
      change _ ↔ d ∈ L.events ∧ e ∈ L.events ∧ _
      simp [hd, he]
  have order : P.dep 1 2 ↔ edge = some true := by
    rw [show P = buildSeq I L _ _ _ from rfl, buildSeq_dep]
    change 1 ∈ 0 :: 1 :: A.events ∧ 2 ∈ 0 :: 1 :: A.events ∧ _ ↔ _
    cases edge <;> simp [es, Copy.edge, b]
  have wi : Write I c.thread c.src (.val i) .relaxed (fun _ => i) :=
    optionalLiteral_write 0 c.thread c.src i true
  let h : StoreSkip c.thread c.reg c.src c.dst i c.stored g P :=
    ⟨I, c.load, A, Model.init, T, L, _, _, _, _, wi, Copy.read c, wr, skip_init, br, inner, outer⟩
  refine ⟨P, 1, ⟨h⟩, ?_, ?_⟩
  · apply (StoreSkip.complete_iff_test h distinct fresh test guard init ?_ ?_).mpr
    · intro d sel
      have unique : d = 1 := List.mem_singleton.mp sel.1
      subst d
      change (test c.loaded ↔ A.events ≠ []) ∧ ∀ e ∈ A.events, P.dep 1 e ∨ test i
      rw [taken, es]
      cases edge with
      | none => simp
      | some flag =>
        simp [order]
        cases flag
        · exact .inr (free rfl)
        · exact .inl rfl
    · intro d hd; rw [List.mem_singleton.mp hd]; exact fun _ => Iff.rfl
    · intro e _ w
      change (A.pre e).Holds w
      cases edge <;> exact holds_tt w
  · have pair := projects_right outer.union outer.labels
    have rd := projects_trans pair (projects_left inner.union inner.labels)
    have one : 1 ∈ c.load.events := List.mem_cons_self
    have lab : P.label 1 = c.readLabel := (rd.label 1 one).trans ((Copy.read c).label 1 one)
    have only (f : Event) (hf : f ∈ P.events) (read : (P.label f).isRead) : f = 1 := by
      rcases (outer.union.events f).mp hf with hi | hp
      · simp [outer.labels.left f hi, wi.label f hi, Action.isRead] at read
      rcases (inner.union.events f).mp hp with hl | hs
      · exact List.mem_singleton.mp hl
      · have mem : f ∈ h.store.events := hs
        have dest := ((StoreSkip.destination h distinct f _).mpr ⟨mem, rfl⟩).2
        simp [dest, Action.isRead] at read
    cases edge with
    | none =>
      refine ⟨rd.sub 1 one, lab, only, ?_⟩
      intro e he v label
      have mem := ((StoreSkip.destination h distinct e v).mp ⟨he, label⟩).1
      exact List.not_mem_nil mem
    | some flag =>
      obtain ⟨he, label⟩ := (StoreSkip.destination h distinct 2 _).mpr ⟨List.mem_cons_self, rfl⟩
      exact ⟨2, ⟨rd.sub 1 one, he, lab, label, only⟩, by simpa using order⟩

/-- For the Coq statement, absence requires a zero load. A present
write needs a nonzero load, and needs the edge if the initializer is zero. -/
theorem Copy.storeSkip_possible_iff (c : Copy) (i : Value) (edge : Option Bool) (distinct : c.src ≠ c.dst) :
    (∃ (P : Model) (d : Event), Denotes c.thread (storeSkip c.reg c.src c.dst i c.stored) P ∧
      P.Complete ∧ c.StoreOutcome P d edge) ↔
      (c.loaded ≠ 0 ↔ edge.isSome) ∧ (edge = some false → i ≠ 0) := by
  simp only [storeSkip_iff]
  exact Copy.storeSkip_guard_iff c i edge distinct (.neg (.eqEE (.reg c.reg) (.val 0)))
    rfl (· ≠ 0) (by intro w; rw [holds_neg]; simp [Formula.Holds, Formula.eval, Expr.eval])

/-- §4.6's equality-to-one test as a formula under the same Coq rules. -/
theorem Copy.storeSkip_eq_one_iff (c : Copy) (i : Value) (edge : Option Bool) (distinct : c.src ≠ c.dst) :
    (∃ (P : Model) (d : Event), Nonempty (StoreSkip c.thread c.reg c.src c.dst i c.stored
      (.eqEE (.reg c.reg) (.val 1)) P) ∧ P.Complete ∧ c.StoreOutcome P d edge) ↔
      (c.loaded = 1 ↔ edge.isSome) ∧ (edge = some false → i = 1) := by
  exact Copy.storeSkip_guard_iff c i edge distinct (.eqEE (.reg c.reg) (.val 1))
    rfl (· = 1) (by simp [Formula.Holds, Formula.eval, Expr.eval])

end Silmaril.Proofs.Semantics.PwT
