module

public import Silmaril.Semantics.PwT.Copy.Defs
public import Silmaril.Semantics.PwT.Examples.Thms

public section

namespace Silmaril.Proofs.Semantics.PwT
open Silmaril.Semantics Silmaril.Semantics.PwT

/-! ## Witnesses for the full Coq statement rules -/

theorem Copy.read (c : Copy) :
    Read c.load c.thread c.reg .relaxed c.src (fun _ => c.loaded) (fun _ => .tt) := by
  constructor
  · simp [Exclusive, Copy.load, Model.ofNamed]
  · intro e he
    change e ∈ [1] at he
    simp [Copy.load, ofNamed_label, he, Copy.readLabel]
  · intro e w
    simp [readPre, Copy.load, Model.ofNamed]
  · intro e he w
    simp [Copy.load, Model.ofNamed] at he
    simp [Copy.load, Model.ofNamed, he]
  · intro D inst p s w
    have eq : inst = fun e => Classical.propDecidable (D e) := Subsingleton.elim _ _
    subst inst
    classical
    rw [holds_readPT]
    simp [Copy.load, Model.ofNamed]
  · intro w; simp [Copy.load, Model.ofNamed]
  · intro d e; simp [Copy.load, ofNamed_dep]
  · intro _; rfl

theorem Copy.write (c : Copy) :
    Write c.store c.thread c.dst (.reg c.reg) .relaxed (fun _ => c.stored) := by
  constructor
  · simp [Exclusive, Copy.store, Model.ofNamed]
  · intro e he
    change e ∈ [2] at he
    simp [Copy.store, ofNamed_label, he, Copy.writeLabel]
  · intro e w
    simp [writePre, Copy.store, Copy.guard, Model.ofNamed]
  · intro e he w
    simp [Copy.store, Model.ofNamed] at he
    simp [Copy.store, Model.ofNamed, he]
  · intro e d v w
    by_cases h : e = 2 <;> simp [Copy.store, Model.ofNamed, h, Copy.guard, Formula.Holds,
      Formula.tt, Formula.eval, Expr.eval, World.setEReg]
  · intro D p w
    change (writePT _ _ c.guard p).Holds w ↔ (writePT _ _ (c.guard.disj .ff) p).Holds w
    simp [writePT, Formula.Holds, Formula.eval]
  · intro w; simp [Model.enabled, Copy.store, Model.ofNamed]
  · intro d e; simp [Copy.store, ofNamed_dep]
  · rfl
  · intro _ _
    exact ⟨⟨fun _ => 0, fun _ => c.stored, fun _ => 0, fun _ => false⟩, BEq.rfl⟩

theorem Copy.pair_dep (c : Copy) (b : Bool) (d e : Event) :
    (c.pair b).dep d e ↔ Copy.edge b d e := by
  rw [Copy.pair, buildSeq_dep]
  constructor
  · exact fun h => h.2.2
  · rintro ⟨hb, rfl, rfl⟩
    exact ⟨by change 1 ∈ [1, 2]; decide, by change 2 ∈ [1, 2]; decide, hb, rfl, rfl⟩

theorem Copy.pair_seq (c : Copy) (b : Bool) : Seq (c.pair b) c.load c.store := by
  rw [Copy.pair, buildSeq_iff (read_wf (Copy.read c)) (write_wf (Copy.write c))]
  have rd : c.load.events = [1] := rfl
  have wr : c.store.events = [2] := rfl
  simp [rd, wr, Copy.edge, dep_irrefl]

theorem Copy.pair_denotes (c : Copy) (b : Bool) : Denotes c.thread c.stmt (c.pair b) :=
  .seq (.read (Copy.read c)) (.write (Copy.write c)) (Copy.pair_seq c b)

theorem Copy.initialized_dep (c : Copy) (i : Value) (b : Bool) (d e : Event) :
    (c.initialized i b).dep d e ↔ Copy.edge b d e := by
  rw [Copy.initialized, buildSeq_dep]
  constructor
  · exact fun h => h.2.2
  · rintro ⟨hb, rfl, rfl⟩
    exact ⟨by change 1 ∈ [0, 1, 2]; decide, by change 2 ∈ [0, 1, 2]; decide, hb, rfl, rfl⟩

theorem Copy.initialized_seq (c : Copy) (i : Value) (b : Bool) :
    Seq (c.initialized i b) (literalWrites [0] c.thread c.src i) (c.pair b) := by
  rw [Copy.initialized, buildSeq_iff (literal_complete _ _ _ _).wf (Copy.pair_seq c b).wf]
  have init : (literalWrites [0] c.thread c.src i).events = [0] := rfl
  have rest : (c.pair b).events = [1, 2] := rfl
  simp [init, rest, Copy.edge, dep_irrefl, Copy.pair_dep]

theorem Copy.initialized_denotes (c : Copy) (i : Value) (b : Bool) :
    Denotes c.thread (c.prefixed i) (c.initialized i b) :=
  .seq (literal_store _ _ _ _) (Copy.pair_denotes c b) (Copy.initialized_seq c i b)

/-! ## Discharging the store precondition -/

theorem Copy.pair_labels (c : Copy) (b : Bool) :
    (c.pair b).label 1 = c.readLabel ∧ (c.pair b).label 2 = c.writeLabel := by
  have labels := (Copy.pair_seq c b).labels
  exact ⟨(labels.left 1 List.mem_cons_self).trans ((Copy.read c).label 1 List.mem_cons_self),
    (labels.right 2 List.mem_cons_self).trans ((Copy.write c).label 2 List.mem_cons_self)⟩

/-- The exact pointwise formula, including the Q premise inside R4. -/
theorem Copy.store_pre (c : Copy) (b : Bool) (w : World) :
    ((c.pair b).pre 2).Holds w ↔
      ((w.q c.src → c.loaded = w.ereg 1 ∨ (b = false ∧ w.loc c.src = w.ereg 1)) →
        w.ereg 1 = c.stored) := by
  classical
  rw [(Copy.pair_seq c b).pre 2 w]
  have rd : c.load.events = [1] := rfl
  have wr : c.store.events = [2] := rfl
  simp [seqPre, rd, wr, (Copy.pair_labels c b).2, Copy.writeLabel, Action.isRead]
  change (readCase c.reg c.src 1 c.loaded (decide ((c.pair b).dep 1 2)) c.guard).Holds w ↔ _
  rw [holds_readCase]
  simp [Copy.pair_dep, Copy.edge, Copy.guard, Formula.Holds, Formula.eval, Expr.eval, World.setReg]

/-- With a free event register, even a mismatched store has a satisfying world. -/
theorem Copy.store_satisfiable (c : Copy) (b : Bool) : ((c.pair b).pre 2).Satisfiable := by
  let w : World := ⟨fun _ => 0, fun _ => 0, fun _ => c.stored, fun _ => true⟩
  exact ⟨w, (Copy.store_pre _ _ _).mpr (fun _ => rfl)⟩

/-- Label consistency fixes the read's event register, but imposes no edge. -/
theorem Copy.store_consistent_iff (c : Copy) (b : Bool) :
    (c.pair b).Consistent ((c.pair b).pre 2) ↔ c.loaded = c.stored := by
  have labels := Copy.pair_labels c b
  have es : (c.pair b).events = [1, 2] := rfl
  have values (e : Event) (v : Value) : (e, v) ∈ (c.pair b).theta ↔ e = 1 ∧ v = c.loaded := by
    rw [mem_theta, es]
    by_cases he : e = 1
    · simp [he, labels.1, Copy.readLabel, eq_comm]
    · by_cases hw : e = 2 <;> simp [he, hw, labels.2, Copy.writeLabel]
  rw [consistent_iff]
  constructor
  · rintro ⟨w, agree, hp⟩
    have eq := agree 1 c.loaded (by simp [values])
    exact eq.symm.trans ((Copy.store_pre _ _ _).mp hp (fun _ => .inl eq.symm))
  · intro h
    let w : World := ⟨fun _ => 0, fun _ => 0, fun _ => c.loaded, fun _ => true⟩
    refine ⟨w, ?_, (Copy.store_pre _ _ _).mpr (fun _ => h)⟩
    simp [Model.Agrees, values, w]

private theorem bound_iff (v u i : Value) (b : Bool) :
    (∀ z, v = z ∨ (b = false ∧ i = z) → z = u) ↔ v = u ∧ (b = true ∨ i = u) := by
  constructor
  · intro h
    refine ⟨h v (.inl rfl), ?_⟩
    cases b
    · exact .inr (h i (.inr ⟨rfl, rfl⟩))
    · exact .inl rfl
  · rintro ⟨eq, ok⟩ z (rfl | ⟨hb, rfl⟩)
    · exact eq
    · simpa [hb] using ok

/-- Under the §4.5 Q assumption, bind the read's event register universally.
A single world with a false antecedent cannot establish this result. -/
theorem Copy.bound_store_pre (c : Copy) (b : Bool) (w : World) (q : w.q c.src = true) :
    (∀ z, ((c.pair b).pre 2).Holds (w.setEReg 1 z)) ↔
      c.loaded = c.stored ∧ (b = true ∨ w.loc c.src = c.stored) := by
  simp only [Copy.store_pre, World.setEReg, q, ↓reduceIte, true_implies]
  exact bound_iff _ _ _ _

/-- S5 always uses the full left support, even in the edge-free witness. -/
theorem Copy.pair_term (c : Copy) (b : Bool) (w : World) :
    (c.pair b).termination.Holds w ↔
      ((w.q c.src → c.loaded = w.ereg 1) → w.ereg 1 = c.stored) := by
  classical
  rw [(Copy.pair_seq c b).termination w, seqTerm, holds_conj]
  change Formula.tt.Holds w ∧
    (readCase c.reg c.src 1 c.loaded (decide (c.load.support 1)) c.guard).Holds w ↔ _
  rw [holds_readCase]
  have he : c.load.support 1 := List.mem_cons_self
  simp [he, Copy.guard, Formula.Holds, Formula.tt, Formula.eval, Expr.eval, World.setReg]

private theorem prefix_eval (c : Copy) (i : Value) (D : EventSet) (p : Formula) (w : World) :
    ((literalWrites [0] c.thread c.src i).transform D p).Holds w ↔
      p.Holds ((w.setQ c.src true).setLoc c.src i) := by
  simp only [literalWrites, Model.ofNamed, writePT, Formula.Holds, eval_substQ, eval_substLoc]
  rfl

private theorem after_prefix (c : Copy) (i : Value) (b : Bool) (e : Event)
    (he : e = 1 ∨ e = 2) (w : World) :
    ((c.initialized i b).pre e).Holds w ↔
      ((c.pair b).pre e).Holds ((w.setQ c.src true).setLoc c.src i) := by
  rw [(Copy.initialized_seq c i b).pre e w]
  have h₁ : e ∉ (literalWrites [0] c.thread c.src i).events := by
    change e ∉ [0]; rcases he with rfl | rfl <;> decide
  have h₂ : e ∈ (c.pair b).events := by change e ∈ [1, 2]; simpa using he
  simp [seqPre, h₁, h₂, prefix_eval]

/-- The initializer discharges Q and fixes the local value of the source. -/
theorem Copy.initialized_store_pre (c : Copy) (i : Value) (b : Bool) (w : World) :
    ((c.initialized i b).pre 2).Holds w ↔
      (c.loaded = w.ereg 1 ∨ (b = false ∧ i = w.ereg 1) → w.ereg 1 = c.stored) := by
  rw [after_prefix _ _ _ _ (.inr rfl), Copy.store_pre]
  simp [World.setLoc, World.setQ]

/-- Full Coq completeness of the specified three-event witness. -/
theorem Copy.initialized_complete_iff (c : Copy) (i : Value) (b : Bool) :
    (c.initialized i b).Complete ↔ c.loaded = c.stored ∧ (b = true ∨ i = c.stored) := by
  have seq := Copy.initialized_seq c i b
  have es : (c.pair b).events = [1, 2] := rfl
  constructor
  · intro complete
    apply (bound_iff _ _ _ _).mp
    intro z
    let w : World := ⟨fun _ => 0, fun _ => 0, fun _ => z, fun _ => false⟩
    exact (Copy.initialized_store_pre c i b w).mp (complete.pre 2 (by change 2 ∈ [0, 1, 2]; decide) w)
  · intro h
    refine ⟨seq.wf, ?_, ?_⟩
    · intro e he w
      change e ∈ [0, 1, 2] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · rw [seq.pre 0 w]
        simp [seqPre, es, literalWrites, Model.ofNamed]
      · rw [after_prefix _ _ _ _ (.inl rfl), (Copy.pair_seq c b).pre 1]
        simp [seqPre, Copy.load, Copy.store, Model.ofNamed, Formula.Holds, Formula.eval,
          World.setQ, World.setLoc]
      · exact (Copy.initialized_store_pre _ _ _ _).mpr ((bound_iff _ _ _ _).mpr h _)
    · intro w
      rw [seq.termination w, seqTerm, holds_conj, prefix_eval, Copy.pair_term]
      refine ⟨holds_tt w, ?_⟩
      simp [World.setQ, World.setLoc, h.1, eq_comm]

/-! ## Exclusions for arbitrary derivations -/

/-- Coq keeps Q free. No result of a bare read followed by a write can be
complete, regardless of the labels, guards, order or size of the result. -/
theorem Copy.bare_incomplete (c : Copy) {P : Model} (h : Denotes c.thread c.stmt P) :
    ¬ P.Complete := by
  intro full
  cases h with
  | @seq _ A B _ _ a b s =>
    cases a with
    | read rd =>
      cases b with
      | write wr =>
        obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil A.events (read_nonempty rd)
        have hb : d ∉ B.events := by
          intro hit
          have clash := (s.labels.left d hd).symm.trans (s.labels.right d hit)
          simp [rd.label d hd, wr.label d hit] at clash
        let w : World := ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => false⟩
        have hp := full.pre d ((s.union.events d).mpr (.inl hd)) w
        rw [s.pre d w] at hp
        simp only [seqPre, hd, hb, ↓reduceIte] at hp
        have q := rd.pre d w hp
        simp [readPre, hd, Formula.Holds, Formula.eval, w] at q

theorem Copy.initialized_observes (c : Copy) (i : Value) (b : Bool) :
    c.Observes (c.initialized i b) 1 2 := by
  let P := c.initialized i b
  have es : P.events = [0, 1, 2] := rfl
  have k : (c.pair b).events = [1, 2] := rfl
  have labels := (Copy.initialized_seq c i b).labels
  have l₀ : P.label 0 = ⟨.store .plain .relaxed c.src i, c.thread⟩ := by
    rw [labels.left 0 List.mem_cons_self]
    simp [literalWrites, ofNamed_label]
  have l₁ : P.label 1 = c.readLabel :=
    (labels.right 1 (by simp [k])).trans (Copy.pair_labels c b).1
  have l₂ : P.label 2 = c.writeLabel :=
    (labels.right 2 (by simp [k])).trans (Copy.pair_labels c b).2
  change c.Observes P 1 2
  refine ⟨by simp [es], by simp [es], l₁, l₂, ?_⟩
  simp [es, l₀, l₂, Copy.writeLabel, Action.isRead]

/-- Take the fallback register to be r and make its value equal to the
event-register value. R4 forces the postcondition whether a guard fires
or not. No exhaustive-guards premise is required. -/
private theorem read_forces {A : Model} {α : ThreadId} {r : Reg} {x : Loc}
    {v : Event → Value} {g : Event → Formula} (rd : Read A α r .relaxed x v g)
    (d : Event) (unique : ∀ f ∈ A.events, f = d) (D : EventSet) (p : Formula) (w : World)
    (same : w.reg r = w.ereg d)
    (allowed : v d = w.ereg d ∨ (¬ D d ∧ w.loc x = w.ereg d))
    (h : (A.transform D p).Holds w) : p.Holds (w.setReg r (w.ereg d)) := by
  classical
  rw [rd.transform D p r w, holds_readPT] at h
  by_cases active : ∃ f ∈ A.events, (g f).Holds w
  · obtain ⟨f, hf, hg⟩ := active
    have eq := unique f hf
    subst f
    apply (holds_readCase _ _ _ _ _ _ _).mp (h.1 d hf hg)
    intro _
    simpa using allowed
  · have hp := h.2 (fun f hf hg => active ⟨f, hf, hg⟩)
    simpa [Formula.Holds, Expr.eval, same] using hp

private theorem copy_constraint (c : Copy) {P : Model} (h : Denotes c.thread c.stmt P)
    {d e : Event} (obs : c.Observes P d e) (w : World) (same : w.reg c.reg = w.ereg d)
    (allowed : c.loaded = w.ereg d ∨ (¬ P.dep d e ∧ w.loc c.src = w.ereg d))
    (pre : (P.pre e).Holds w) : w.ereg d = c.stored := by
  cases h with
  | @seq _ A B _ _ a b s =>
    cases a with
    | @read _ _ _ _ v g rd =>
      cases b with
      | @write _ _ _ _ u wr =>
        have unique (f : Event) (hf : f ∈ A.events) : f = d := by
          apply obs.onlyRead f ((s.union.events f).mpr (.inl hf))
          simp [s.labels.left f hf, rd.label f hf, Action.isRead]
        obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil A.events (read_nonempty rd)
        have hd : d ∈ A.events := unique f hf ▸ hf
        have hv : v d = c.loaded := by
          simpa [s.labels.left d hd, rd.label d hd, Copy.readLabel] using obs.readLabel
        have ha : e ∉ A.events := by
          intro hit
          have clash := obs.writeLabel
          simp [s.labels.left e hit, rd.label e hit, Copy.writeLabel] at clash
        have hb := ((s.union.events e).mp obs.writeMem).resolve_left ha
        have hu : u e = c.stored := by
          simpa [s.labels.right e hb, wr.label e hb, Copy.writeLabel] using obs.writeLabel
        rw [s.pre e w] at pre
        simp [seqPre, ha, hb, obs.writeLabel, Copy.writeLabel, Action.isRead] at pre
        have post := read_forces rd d unique (fun f => P.dep f e) (B.pre e) w same
          (by simpa [hv] using allowed) pre
        simpa [writePre, hb, hu, Formula.Holds, Formula.eval, Expr.eval, World.setReg] using
          wr.pre e _ post

/-- For distinct locations, every complete derivation with the observed
single read and destination write satisfies the same value/edge constraint.
No specific initializer guard, support list or order is assumed. -/
theorem Copy.initialized_necessary (c : Copy) (i : Value) (distinct : c.src ≠ c.dst)
    {P : Model} {d e : Event} (h : Denotes c.thread (c.prefixed i) P) (full : P.Complete)
    (obs : c.Observes P d e) :
    c.loaded = c.stored ∧ (P.dep d e ∨ i = c.stored) := by
  cases h with
  | @seq _ A B _ _ a b s =>
    cases a with
    | write wr =>
      have nd : d ∉ A.events := by
        intro hd
        have clash := obs.readLabel
        simp [s.labels.left d hd, wr.label d hd, Copy.readLabel] at clash
      have ne : e ∉ A.events := by
        intro he
        have clash := obs.writeLabel
        simp [s.labels.left e he, wr.label e he, Copy.writeLabel, distinct] at clash
      have hd := ((s.union.events d).mp obs.readMem).resolve_left nd
      have he := ((s.union.events e).mp obs.writeMem).resolve_left ne
      have right := projects_right s.union s.labels
      have sub : c.Observes B d e :=
        ⟨hd, he, (right.label d hd).symm.trans obs.readLabel,
          (right.label e he).symm.trans obs.writeLabel,
          fun f hf hread => obs.onlyRead f (right.sub f hf) (by rw [right.label f hf]; exact hread)⟩
      have force (z : Value) (ok : c.loaded = z ∨ (¬ P.dep d e ∧ i = z)) : z = c.stored := by
        let w : World := ⟨fun _ => 0, fun _ => z, fun _ => z, fun _ => false⟩
        have hp := full.pre e obs.writeMem w
        rw [s.pre e w] at hp
        simp [seqPre, ne, he] at hp
        rw [wr.transform _ _ w] at hp
        let w' := (w.setQ c.src (A.enabled.eval w)).setLoc c.src i
        have pre : (B.pre e).Holds w' := by
          simpa [writePT, Formula.Holds, Expr.eval, w'] using hp
        apply copy_constraint c b sub w' rfl _ pre
        simpa [w', w, World.setQ, World.setLoc, right.order d hd e he] using ok
      refine ⟨force _ (.inl rfl), ?_⟩
      by_cases order : P.dep d e
      · exact .inl order
      · exact .inr (force _ (.inr ⟨order, rfl⟩))

/-- Exact existence criterion at distinct locations for the one-read observation.
The Boolean records presence of the read-to-write edge only. -/
theorem Copy.possible_iff (c : Copy) (i : Value) (b : Bool) (distinct : c.src ≠ c.dst) :
    (∃ (P : Model) (d e : Event), Denotes c.thread (c.prefixed i) P ∧ P.Complete ∧
      c.Observes P d e ∧ (P.dep d e ↔ b = true)) ↔
      c.loaded = c.stored ∧ (b = true ∨ i = c.stored) := by
  constructor
  · rintro ⟨P, d, e, h, full, obs, edge⟩
    simpa only [edge] using Copy.initialized_necessary c i distinct h full obs
  · intro ok
    refine ⟨c.initialized i b, 1, 2, Copy.initialized_denotes c i b,
      (Copy.initialized_complete_iff c i b).mpr ok, Copy.initialized_observes c i b, ?_⟩
    simp [Copy.initialized_dep, Copy.edge]

end Silmaril.Proofs.Semantics.PwT
