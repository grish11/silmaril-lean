module

import Silmaril.Semantics.PwT.SelectedCopy.Thms
import Silmaril.Semantics.PwT.Copy.Thms

/-! One initializer, two alternative reads (one repeated), and one destination write. -/

namespace Silmaril.Semantics.PwT

private def x : Loc := ⟨1, by decide⟩
private def y : Loc := ⟨2, by decide⟩
private def r : Reg := ⟨3, by decide⟩

private def guard (a : Loc) (d : Event) : Formula :=
  if d = 1 then .q a else (Formula.q a).neg

private def value (v : Value) (d : Event) : Value := if d = 1 then 1 else v

private noncomputable def loads (a : Loc) (v : Value) : Model :=
  readAlternatives [1, 3, 1] initThread r .relaxed x (value v) (guard a)

private theorem rd (a : Loc) (v : Value) :
    Read (loads a v) initThread r .relaxed x (value v) (guard a) := by
  apply (readAlternatives_iff _ _ _ _ _ _ _).mpr
  refine ⟨?_, ?_, ?_⟩
  · simp [Exclusive, guard, Formula.Satisfiable]
  · intro w; simp [guard]; grind
  · intro d; unfold guard; split <;> rfl

private def spec : Copy := ⟨initThread, r, x, y, 1, 1⟩

private def dest : Model := spec.store

private theorem wr : Write dest initThread y (.reg r) .relaxed (fun _ => 1) :=
  Copy.write spec

private def edge (b : Bool) (d e : Event) : Prop :=
  (d = 1 ∨ (d = 3 ∧ b = true)) ∧ e = 2

private theorem irr (b : Bool) (e : Event) : ¬ edge b e e := by
  unfold edge; grind

private theorem trans (b : Bool) {d e f : Event} (h : edge b d e) (k : edge b e f) :
    edge b d f := ⟨h.1, k.2⟩

private noncomputable def pair (a : Loc) (v : Value) (b : Bool) : Model :=
  buildSeq (loads a v) dest (edge b) (irr b) (trans b)

private def init : Model := literalWrites [0] initThread x 0

private noncomputable def result (a : Loc) (v : Value) (b : Bool) : Model :=
  buildSeq init (pair a v b) (edge b) (irr b) (trans b)

private theorem inner (a : Loc) (v : Value) (b : Bool) : Seq (pair a v b) (loads a v) dest := by
  rw [pair, buildSeq_iff (read_wf (rd a v)) (write_wf wr)]
  have l : (loads a v).events = [1, 3, 1] := rfl
  have s : dest.events = [2] := rfl
  simp [l, s, edge, (rd a v).dep, wr.dep]

private theorem outer (a : Loc) (v : Value) (b : Bool) : Seq (result a v b) init (pair a v b) := by
  have wf : init.WF := (literal_complete [0] initThread x 0).wf
  rw [result, buildSeq_iff wf (inner a v b).wf]
  have h : init.events = [0] := rfl
  have k : (pair a v b).events = [1, 3, 1, 2] := rfl
  refine ⟨by simp [h, k], by simp [h, edge, dep_irrefl], ?_⟩
  intro d hd e he
  rw [pair, buildSeq_dep]
  change _ ↔ d ∈ (pair a v b).events ∧ e ∈ (pair a v b).events ∧ _
  simp [hd, he]

private theorem criterion (a : Loc) (v : Value) (b : Bool) :
    (result a v b).Complete ↔ a = x ∨ (v = 1 ∧ b = true) := by
  have initial := literal_store 0 initThread x 0
  cases initial with
  | write hi =>
    let c : CopyWitness initThread r x y 0 (result a v b) :=
      ⟨init, loads a v, dest, pair a v b, _, _, _, _, hi, rd a v, wr, inner a v b, outer a v b⟩
    have rdPre (d : Event) (hd : d ∈ c.load.events) : (c.load.pre d).Equiv (.q x) := by
      change d ∈ [1, 3, 1] at hd
      intro w; simp only [c, loads, readAlternatives, Model.ofNamed, hd, ↓reduceIte]
    have wrPre (e : Event) (he : e ∈ c.store.events) :
        (c.store.pre e).Equiv (.eqEE (.reg r) (.val (c.stored e))) := by
      change e ∈ [2] at he
      rw [List.mem_singleton.mp he]; exact fun _ => Iff.rfl
    have third : c.Selectable 3 ↔ a ≠ x := by
      have mem : 3 ∈ c.load.events := by change 3 ∈ [1, 3, 1]; decide
      constructor
      · rintro ⟨_, w, hg⟩ rfl
        simp [c, guard, afterInit, World.setLoc, World.setQ, Formula.Holds, Formula.eval] at hg
      · intro ne
        refine ⟨mem, ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => false⟩, ?_⟩
        simp [c, guard, afterInit, World.setLoc, World.setQ, Formula.Holds, Formula.eval, Ne.symm ne]
    have order (d : Event) (hd : d = 1 ∨ d = 3) : (result a v b).dep d 2 ↔ edge b d 2 := by
      rw [result, buildSeq_dep]
      change d ∈ [0, 1, 3, 1, 2] ∧ 2 ∈ [0, 1, 3, 1, 2] ∧ _ ↔ _
      rcases hd with rfl | rfl <;> simp
    rw [CopyWitness.complete_iff_values c (by decide) (literal_complete _ _ _ _)
      (by change [2] ≠ []; decide) rdPre wrPre]
    constructor
    · intro h
      by_cases eq : a = x
      · exact .inl eq
      right
      have hit := h 3 (third.mpr eq) 2 List.mem_cons_self
      simpa [order 3 (.inr rfl), edge, c, value] using hit
    · intro ok d sel e he
      have hd : d = 1 ∨ d = 3 := by
        have mem : d ∈ [1, 3, 1] := sel.1
        simp at mem; grind
      change e ∈ [2] at he
      rw [List.mem_singleton.mp he, order d hd]
      rcases hd with rfl | rfl
      · simp [edge, c, value]
      · simpa [edge, c, value] using ok.resolve_left (third.mp sel)

-- All results denote, even those whose preconditions fail completeness.
example (a : Loc) (v : Value) (b : Bool) :
    Denotes initThread (.seq (.write x .relaxed (.val 0))
      (.seq (.read r x .relaxed) (.write y .relaxed (.reg r)))) (result a v b) :=
  .seq (literal_store _ _ _ _) (.seq (.read (rd a v)) (.write wr) (inner a v b)) (outer a v b)

-- The second read is still listed, but initialization makes its guard false.
example : (result x 9 false).Complete ∧ ¬ (result x 9 false).dep 3 2 ∧
    (result x 9 false).label 3 = ⟨.load false .relaxed x 9, initThread⟩ ∧
    (result x 9 false).label 2 = ⟨.store .plain .relaxed y 1, initThread⟩ := by
  have seq := inner x 9 false
  have out := outer x 9 false
  have hl : 3 ∈ (loads x 9).events := by change 3 ∈ [1, 3, 1]; decide
  have hw : 2 ∈ dest.events := List.mem_cons_self
  refine ⟨(criterion x 9 false).mpr (.inl rfl), ?_, ?_, ?_⟩
  · simp [result, buildSeq_dep, edge]
  · rw [out.labels.right 3 ((seq.union.events 3).mpr (.inl hl)), seq.labels.left 3 hl,
      (rd x 9).label 3 hl]
    rfl
  · rw [out.labels.right 2 ((seq.union.events 2).mpr (.inr hw)), seq.labels.right 2 hw, wr.label 2 hw]

-- At Qy, both guards remain selectable. Both edges and matching values matter.
example : (result y 1 true).Complete := (criterion y 1 true).mpr (.inr ⟨rfl, rfl⟩)

example : ¬ (result y 1 false).Complete := by rw [criterion]; decide

example : ¬ (result y 9 true).Complete := by rw [criterion]; decide

-- Both values pass a nonzero test, even though they cannot both match
-- the destination write. With a zero initializer both names need edges.
example : ∀ w, ((loads y 9).transform (fun _ => True)
    (.neg (.eqEE (.reg r) (.val 0)))).Holds (afterInit w x 0) := by
  apply (read_afterInit_nonzero (rd y 9) _ _).mpr
  intro d _ _
  by_cases h : d = 1 <;> simp [value, h]

example : ¬ ∀ w, ((loads y 9).transform (fun d => d = 1)
    (.neg (.eqEE (.reg r) (.val 0)))).Holds (afterInit w x 0) := by
  intro h
  have tests := (read_afterInit_nonzero (rd y 9) _ _).mp h
  let w : World := ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => false⟩
  have hit := tests 3 (by change 3 ∈ [1, 3, 1]; decide) ⟨w, by unfold Formula.Holds; decide⟩
  simp at hit

-- Recover the single-read necessity theorem from the result-label projection.
example (c : Copy) (i : Value) (distinct : c.src ≠ c.dst)
    {P : Model} {d e : Event} (h : Denotes c.thread (c.prefixed i) P) (full : P.Complete)
    (obs : c.Observes P d e) :
    c.loaded = c.stored ∧ (P.dep d e ∨ i = c.stored) := by
  obtain ⟨f, hf, lab, edge⟩ := copy_observed distinct h full obs.writeMem obs.writeLabel
  have eq := obs.onlyRead f hf (by simp [lab, Action.isRead])
  subst f
  refine ⟨?_, edge⟩
  simpa [obs.readLabel, Copy.readLabel] using lab

end Silmaril.Semantics.PwT
