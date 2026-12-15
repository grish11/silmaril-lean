module

public import Silmaril.Semantics.PwT.SelectedCopy.Defs
public import Silmaril.Semantics.PwT.Sequence.Thms

public section

namespace Silmaril.Proofs.Semantics.PwT
open Silmaril.Semantics Silmaril.Semantics.PwT

/-! ## The unbound R4 formula at an active alternative -/

/-- Exclusivity, coverage and guard freshness characterize READ for this
candidate. Coverage implies nonemptiness, including for acquiring modes. -/
theorem readAlternatives_iff (es : List Event) (α : ThreadId) (r : Reg)
    (μ : Mode) (x : Loc) (v : Event → Value) (g : Event → Formula) :
    Read (readAlternatives es α r μ x v g) α r μ x v g ↔
      Exclusive es g ∧ (Formula.disjList (es.map g)).Tautology ∧ ∀ e, (g e).usedERegs = [] := by
  constructor
  · intro h
    refine ⟨h.exclusive, ?_, h.noERegs⟩
    intro w
    obtain ⟨d, ⟨hd, hg⟩, _⟩ := read_unique h w
    exact (holds_disjList w _).mpr ⟨g d, List.mem_map_of_mem hd, hg⟩
  · rintro ⟨ex, cover, fresh⟩
    have ne : es ≠ [] := by
      intro empty
      have h := cover ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => false⟩
      simp [empty] at h
    refine ⟨ex, ?_, fun _ _ h => h, ?_, ?_, ?_, ?_, fresh⟩
    · intro e he
      change e ∈ es at he
      simp [readAlternatives, ofNamed_label, he]
    · intro e he w
      change e ∉ es at he
      simp [readAlternatives, Model.ofNamed, he]
    · intro D inst p s
      have eq : inst = fun e => Classical.propDecidable (D e) := Subsingleton.elim _ _
      subst inst
      classical
      exact readPT_fallback es r x v g D r s cover p
    · intro w; simp [readAlternatives, Model.ofNamed, ne]
    · intro d e; simp [readAlternatives, ofNamed_dep]

/-- Keep the actual index and the event register free. At an active guard
R1 eliminates the other alternatives and the fallback cannot apply. -/
theorem read_selected {P : Model} {α : ThreadId} {r : Reg} {μ : Mode} {x : Loc}
    {v : Event → Value} {g : Event → Formula} (rd : Read P α r μ x v g)
    (D : EventSet) (p : Formula) (w : World) {d : Event}
    (hd : d ∈ P.events) (active : (g d).Holds w) :
    (P.transform D p).Holds w ↔
      ((w.q x → v d = w.ereg d ∨ (¬ D d ∧ w.loc x = w.ereg d)) →
        p.Holds (w.setReg r (w.ereg d))) := by
  classical
  rw [rd.transform D p r w, holds_readPT]
  have step := holds_readCase r x d (v d) (decide (D d)) p w
  simp only [decide_eq_false_iff_not] at step
  constructor
  · exact fun h => step.mp (h.1 d hd active)
  · intro h
    refine ⟨?_, fun absent => (absent d hd active).elim⟩
    intro e he hg
    rw [rd.exclusive e he d hd ⟨w, (holds_conj _ _ _).mpr ⟨hg, active⟩⟩]
    exact step.mpr h

private theorem read_initialized {P : Model} {α : ThreadId} {r : Reg} {μ : Mode} {x : Loc}
    {v : Event → Value} {g : Event → Formula} (rd : Read P α r μ x v g)
    (D : EventSet) (p : Formula) (w : World) (i : Value) {d : Event}
    (hd : d ∈ P.events) (active : (g d).Holds (afterInit w x i)) :
    (P.transform D p).Holds (afterInit w x i) ↔
      (v d = w.ereg d ∨ (¬ D d ∧ i = w.ereg d) → p.Holds ((afterInit w x i).setReg r (w.ereg d))) := by
  rw [read_selected rd D p _ hd active]
  simp [afterInit, World.setQ, World.setLoc]

/-- Lift the active-guard rule to all initialized worlds. The postcondition
must be invariant under updates to the listed read registers. -/
theorem read_afterInit_iff {P : Model} {α : ThreadId} {r : Reg} {μ : Mode} {x : Loc}
    {v : Event → Value} {g : Event → Formula} (rd : Read P α r μ x v g)
    (i : Value) (D : EventSet) (p : Formula)
    (invariant : ∀ d ∈ P.events, ∀ z, (p.substERegVal d z).Equiv p) :
    (∀ w, (P.transform D p).Holds (afterInit w x i)) ↔
      ∀ w d, d ∈ P.events → (g d).Holds (afterInit w x i) →
        ∀ z, v d = z ∨ (¬ D d ∧ i = z) → p.Holds ((afterInit w x i).setReg r z) := by
  constructor
  · intro h w d hd hg z hz
    have stable : (g d).Holds (afterInit (w.setEReg d z) x i) := by
      change (g d).eval ((afterInit w x i).setEReg d z) = true
      rwa [eval_noERegs _ (rd.noERegs d)]
    have post := (read_initialized rd D p _ i hd stable).mp (h (w.setEReg d z))
    have value : (w.setEReg d z).ereg d = z := by simp [World.setEReg]
    rw [value] at post
    apply (invariant d hd z _).mp
    rw [Formula.Holds, eval_substERegVal]
    exact post hz
  · intro h w
    obtain ⟨d, ⟨hd, active⟩, _⟩ := read_unique rd (afterInit w x i)
    exact (read_initialized rd D p w i hd active).mpr (h w d hd active _)

/-- The nonzero test used by a Coq register conditional. This concerns
the transformed guard alone, without a branch membership claim. -/
theorem read_afterInit_nonzero {P : Model} {α : ThreadId} {r : Reg} {μ : Mode} {x : Loc}
    {v : Event → Value} {g : Event → Formula} (rd : Read P α r μ x v g)
    (i : Value) (D : EventSet) :
    (∀ w, (P.transform D (.neg (.eqEE (.reg r) (.val 0)))).Holds (afterInit w x i)) ↔
      ∀ d ∈ P.events, (∃ w, (g d).Holds (afterInit w x i)) → v d ≠ 0 ∧ (D d ∨ i ≠ 0) := by
  rw [read_afterInit_iff rd _ _ _ (fun _ _ _ _ => Iff.rfl)]
  simp only [holds_neg]
  simp only [Formula.Holds, Formula.eval, Expr.eval, World.setReg, ↓reduceIte, beq_iff_eq]
  constructor
  · rintro h d hd ⟨w, active⟩
    refine ⟨h w d hd active _ (.inl rfl), ?_⟩
    by_cases dep : D d
    · exact .inl dep
    · exact .inr (h w d hd active _ (.inr ⟨dep, rfl⟩))
  · intro h w d hd hg z hz
    obtain ⟨vne, cond⟩ := h d hd ⟨w, hg⟩
    rcases hz with rfl | ⟨no, rfl⟩
    · exact vne
    · exact cond.resolve_left no

/-- A witness only unpacks the constructors of Denotes. -/
theorem copy_witness_iff (α : ThreadId) (r : Reg) (x y : Loc) (i : Value) (P : Model) :
    Nonempty (CopyWitness α r x y i P) ↔
      Denotes α (.seq (.write x .relaxed (.val i))
        (.seq (.read r x .relaxed) (.write y .relaxed (.reg r)))) P := by
  constructor
  · rintro ⟨c⟩
    exact .seq (.write c.writeInit) (.seq (.read c.read) (.write c.write) c.inner) c.outer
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
            | write wr => exact ⟨⟨_, _, _, _, _, _, _, _, init, rd, wr, inner, outer⟩⟩

/-! ## Projection and initialized worlds -/

variable {α : ThreadId} {r : Reg} {x y : Loc} {i : Value} {P : Model}

private theorem load_not_store (c : CopyWitness α r x y i P) {d : Event}
    (hd : d ∈ c.load.events) : d ∉ c.store.events := by
  intro hs
  have clash := (c.inner.labels.left d hd).symm.trans (c.inner.labels.right d hs)
  simp [c.read.label d hd, c.write.label d hs] at clash

private theorem pair_not_init (c : CopyWitness α r x y i P) (distinct : x ≠ y) {e : Event}
    (he : e ∈ c.pair.events) : e ∉ c.init.events := by
  intro hi
  have clash := (c.outer.labels.left e hi).symm.trans (c.outer.labels.right e he)
  rw [c.writeInit.label e hi] at clash
  rcases (c.inner.union.events e).mp he with hd | hs
  · simp [c.inner.labels.left e hd, c.read.label e hd] at clash
  · simp [c.inner.labels.right e hs, c.write.label e hs, distinct] at clash

private theorem init_transform (c : CopyWitness α r x y i P) (full : c.init.Complete)
    (D : EventSet) (p : Formula) (w : World) :
    (c.init.transform D p).Holds w ↔ p.Holds (afterInit w x i) := by
  have enabled := (c.writeInit.termination w).mp (full.term w)
  rw [c.writeInit.transform D p w]
  unfold Formula.Holds at enabled ⊢
  simp [writePT, enabled, afterInit, Expr.eval]

private theorem pair_pre (c : CopyWitness α r x y i P) (distinct : x ≠ y) (full : c.init.Complete)
    {e : Event} (he : e ∈ c.pair.events) (w : World) :
    (P.pre e).Holds w ↔ (c.pair.pre e).Holds (afterInit w x i) := by
  rw [c.outer.pre e w]
  simp [seqPre, he, pair_not_init c distinct he, init_transform c full]

private theorem load_pre (c : CopyWitness α r x y i P) (distinct : x ≠ y) (full : c.init.Complete)
    {d : Event} (hd : d ∈ c.load.events) (w : World) :
    (P.pre d).Holds w ↔ (c.load.pre d).Holds (afterInit w x i) := by
  rw [pair_pre c distinct full ((c.inner.union.events d).mpr (.inl hd)), c.inner.pre d]
  simp only [seqPre, hd, load_not_store c hd, ↓reduceIte]

private theorem store_transform (c : CopyWitness α r x y i P) (distinct : x ≠ y)
    (full : c.init.Complete) {e : Event} (he : e ∈ c.store.events) (w : World) :
    (P.pre e).Holds w ↔
      (c.load.transform (fun d => P.dep d e) (c.store.pre e)).Holds (afterInit w x i) := by
  have nl : e ∉ c.load.events := fun h => load_not_store c h he
  have pe := (c.inner.union.events e).mpr (.inr he)
  rw [pair_pre c distinct full pe, c.inner.pre e]
  simp [seqPre, nl, he, c.inner.labels.right e he, c.write.label e he, Action.isRead]
  apply family_agree c.inner.wfLeft.family
  intro d hd
  exact ((projects_right c.outer.union c.outer.labels).order d
    ((c.inner.union.events d).mpr (.inl hd)) e pe).symm

/-- Pointwise store precondition at an initialized world. The predecessor
test refers to the final model. No substitution by θ is performed. -/
theorem CopyWitness.store_pre (c : CopyWitness α r x y i P) (distinct : x ≠ y)
    (full : c.init.Complete) (w : World) {d e : Event} (hd : d ∈ c.load.events)
    (active : (c.guard d).Holds (afterInit w x i)) (he : e ∈ c.store.events) :
    (P.pre e).Holds w ↔
      (c.loaded d = w.ereg d ∨ (¬ P.dep d e ∧ i = w.ereg d) →
        (c.store.pre e).Holds ((afterInit w x i).setReg r (w.ereg d))) := by
  rw [store_transform c distinct full he w]
  exact read_initialized c.read _ _ w i hd active

/-- R6 lets the guard stay active while the event register varies. W3
allows removal of that event-register update from the postcondition. -/
theorem CopyWitness.store_taut_iff (c : CopyWitness α r x y i P) (distinct : x ≠ y)
    (full : c.init.Complete) {e : Event} (he : e ∈ c.store.events) :
    (P.pre e).Tautology ↔ ∀ w d, d ∈ c.load.events → (c.guard d).Holds (afterInit w x i) →
      ∀ z, c.loaded d = z ∨ (¬ P.dep d e ∧ i = z) →
        (c.store.pre e).Holds ((afterInit w x i).setReg r z) := by
  simp only [Formula.Tautology, store_transform c distinct full he]
  exact read_afterInit_iff c.read i _ _ (fun d _ z => c.write.invariant e d z)

private theorem init_pre (c : CopyWitness α r x y i P) (distinct : x ≠ y)
    {e : Event} (he : e ∈ c.init.events) : (P.pre e).Equiv (c.init.pre e) := by
  have absent : e ∉ c.pair.events := fun h => pair_not_init c distinct h he
  simpa [seqPre, he, absent] using c.outer.pre e

private theorem init_complete (c : CopyWitness α r x y i P) (distinct : x ≠ y)
    (full : P.Complete) : c.init.Complete := by
  refine ⟨c.outer.wfLeft, ?_, ?_⟩
  · exact fun e he w => (init_pre c distinct he w).mp (full.pre e ((c.outer.union.events e).mpr (.inl he)) w)
  · intro w
    have t := (c.outer.termination w).mp (full.term w)
    exact ((holds_conj w _ _).mp t).1

private theorem term_at (c : CopyWitness α r x y i P) (full : c.init.Complete) (w : World)
    {d : Event} (hd : d ∈ c.load.events) (active : (c.guard d).Holds (afterInit w x i)) :
    P.termination.Holds w ↔
      (c.loaded d = w.ereg d → c.store.enabled.Holds ((afterInit w x i).setReg r (w.ereg d))) := by
  rw [c.outer.termination w, seqTerm, holds_conj, init_transform c full, c.inner.termination,
    seqTerm, holds_conj, read_selected c.read _ _ _ hd active, c.write.termination]
  have dep : c.load.support d := hd
  simp only [full.term w, read_terminates c.read _, true_and, dep, not_true_eq_false, false_and, or_false]
  simp [afterInit, World.setQ, World.setLoc]

/-- An exact criterion for any derivation, including stronger preconditions
than the R3 and W3 lower bounds. Nonemptiness of the store comes from S5. -/
theorem CopyWitness.complete_iff (c : CopyWitness α r x y i P) (distinct : x ≠ y) :
    P.Complete ↔ c.init.Complete ∧ c.store.events ≠ [] ∧
      (∀ d ∈ c.load.events, ∀ w, (c.load.pre d).Holds (afterInit w x i)) ∧
      (∀ e ∈ c.store.events, ∀ w d, d ∈ c.load.events → (c.guard d).Holds (afterInit w x i) →
        ∀ z, c.loaded d = z ∨ (¬ P.dep d e ∧ i = z) →
          (c.store.pre e).Holds ((afterInit w x i).setReg r z)) := by
  constructor
  · intro full
    have init := init_complete c distinct full
    have pre (e : Event) (he : e ∈ c.load.events ∨ e ∈ c.store.events) : (P.pre e).Tautology :=
      full.pre e ((c.outer.union.events e).mpr (.inr ((c.inner.union.events e).mpr he)))
    refine ⟨init, ?_, ?_, ?_⟩
    · let w : World := ⟨fun _ => 0, fun _ => 0, c.loaded, fun _ => false⟩
      obtain ⟨d, ⟨hd, hg⟩, _⟩ := read_unique c.read (afterInit w x i)
      have enabled := (term_at c init w hd hg).mp (full.term w) rfl
      intro empty
      simp [Model.enabled, empty] at enabled
    · exact fun d hd w => (load_pre c distinct init hd w).mp (pre d (.inl hd) w)
    · exact fun e he => (CopyWitness.store_taut_iff c distinct init he).mp (pre e (.inr he))
  · rintro ⟨init, nonempty, loads, stores⟩
    refine ⟨c.outer.wf, ?_, ?_⟩
    · intro e he w
      rcases (c.outer.union.events e).mp he with hi | hp
      · exact (init_pre c distinct hi w).mpr (init.pre e hi w)
      rcases (c.inner.union.events e).mp hp with hl | hs
      · exact (load_pre c distinct init hl w).mpr (loads e hl w)
      · exact (CopyWitness.store_taut_iff c distinct init hs).mpr (stores e hs) w
    · intro w
      obtain ⟨d, ⟨hd, hg⟩, _⟩ := read_unique c.read (afterInit w x i)
      obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ nonempty
      apply (term_at c init w hd hg).mpr
      intro hit
      exact (holds_disjList _ _).mpr
        ⟨c.store.pre e, List.mem_map_of_mem he, stores e he w d hd hg _ (.inl hit)⟩

/-! ## Constraints on selectable alternatives -/

/-- Every selectable read must match every destination write. Without a
dependency the initializer value must match too. -/
theorem CopyWitness.selected_necessary (c : CopyWitness α r x y i P)
    (distinct : x ≠ y) (full : P.Complete) {d e : Event}
    (sel : c.Selectable d) (he : e ∈ c.store.events) :
    c.loaded d = c.stored e ∧ (P.dep d e ∨ i = c.stored e) := by
  obtain ⟨hd, w, active⟩ := sel
  have stores := ((CopyWitness.complete_iff c distinct).mp full).2.2.2 e he w d hd active
  have force (z : Value) (hz : c.loaded d = z ∨ (¬ P.dep d e ∧ i = z)) : z = c.stored e := by
    have eq := c.write.pre e _ (stores z hz)
    simpa [writePre, he, Formula.Holds, Formula.eval, Expr.eval, World.setReg] using eq
  refine ⟨force _ (.inl rfl), ?_⟩
  by_cases order : P.dep d e
  · exact .inl order
  · exact .inr (force _ (.inr ⟨order, rfl⟩))

/-- The value/edge test suffices if the initializer is complete, the
store is nonempty and the load and store use the weakest R3/W3 preconditions. -/
theorem CopyWitness.complete_iff_values (c : CopyWitness α r x y i P) (distinct : x ≠ y)
    (init : c.init.Complete) (nonempty : c.store.events ≠ [])
    (loads : ∀ d ∈ c.load.events, (c.load.pre d).Equiv (.q x))
    (stores : ∀ e ∈ c.store.events, (c.store.pre e).Equiv (.eqEE (.reg r) (.val (c.stored e)))) :
    P.Complete ↔ ∀ d, c.Selectable d → ∀ e ∈ c.store.events,
      c.loaded d = c.stored e ∧ (P.dep d e ∨ i = c.stored e) := by
  constructor
  · exact fun h _ sel _ he => CopyWitness.selected_necessary c distinct h sel he
  · intro h
    apply (CopyWitness.complete_iff c distinct).mpr
    refine ⟨init, nonempty, ?_, ?_⟩
    · intro d hd w
      rw [loads d hd]
      simp [afterInit, World.setQ, World.setLoc, Formula.Holds, Formula.eval]
    · intro e he w d hd active z hz
      obtain ⟨matchVal, edge⟩ := h d ⟨hd, w, active⟩ e he
      have eq : z = c.stored e := hz.elim (fun k => k.symm.trans matchVal)
        (fun ⟨no, k⟩ => k.symm.trans (edge.resolve_left no))
      rw [stores e he]
      simp [Formula.Holds, Formula.eval, Expr.eval, World.setReg, eq]

/-- W1 and completeness force one destination name. Multiplicity in
the support list is unconstrained. -/
theorem CopyWitness.unique_store (c : CopyWitness α r x y i P) (distinct : x ≠ y)
    (full : P.Complete) : ∃! e, e ∈ c.store.events := by
  obtain ⟨_, nonempty, _, stores⟩ := (CopyWitness.complete_iff c distinct).mp full
  let w : World := ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => false⟩
  obtain ⟨d, ⟨hd, hg⟩, _⟩ := read_unique c.read (afterInit w x i)
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ nonempty
  have allStores (f : Event) (hf : f ∈ c.store.events) := stores f hf w d hd hg _ (.inl rfl)
  exact ⟨e, he, fun f hf => c.write.exclusive f hf e he
    ⟨_, (holds_conj _ _ _).mpr ⟨allStores f hf, allStores e he⟩⟩⟩

/-- At the level of result labels, an observed destination write needs
*some* matching read, with a dependency if its value differs from i. -/
theorem copy_observed (distinct : x ≠ y)
    (h : Denotes α (.seq (.write x .relaxed (.val i))
      (.seq (.read r x .relaxed) (.write y .relaxed (.reg r)))) P)
    (full : P.Complete) {e : Event} {v : Value} (he : e ∈ P.events)
    (label : P.label e = ⟨.store .plain .relaxed y v, α⟩) :
    ∃ d ∈ P.events, P.label d = ⟨.load false .relaxed x v, α⟩ ∧ (P.dep d e ∨ i = v) := by
  obtain ⟨c⟩ := (copy_witness_iff _ _ _ _ _ _).mpr h
  have outer := projects_right c.outer.union c.outer.labels
  have rd := projects_trans outer (projects_left c.inner.union c.inner.labels)
  have wr := projects_trans outer (projects_right c.inner.union c.inner.labels)
  have hs : e ∈ c.store.events := by
    rcases (c.outer.union.events e).mp he with hi | hp
    · simp [c.outer.labels.left e hi, c.writeInit.label e hi, distinct] at label
    rcases (c.inner.union.events e).mp hp with hl | hs
    · simp [rd.label e hl, c.read.label e hl] at label
    · exact hs
  have value : c.stored e = v := by simpa [wr.label e hs, c.write.label e hs] using label
  let w : World := ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => false⟩
  obtain ⟨d, ⟨hd, active⟩, _⟩ := read_unique c.read (afterInit w x i)
  obtain ⟨eq, order⟩ := CopyWitness.selected_necessary c distinct full ⟨hd, w, active⟩ hs
  refine ⟨d, rd.sub d hd, ?_, value ▸ order⟩
  rw [rd.label d hd, c.read.label d hd, eq, value]

end Silmaril.Proofs.Semantics.PwT
