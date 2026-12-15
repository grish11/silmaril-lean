module

import Silmaril.Semantics.PwT.MergedReads.Thms

/-! Initialized local part of tc2. Both read labels use the same
location. Only a shared name forces the same event register. -/

namespace Silmaril.Semantics.PwT

private def x : Loc := ⟨1, by decide⟩
private def y : Loc := ⟨2, by decide⟩
private def r : Reg := ⟨3, by decide⟩
private def s : Reg := ⟨4, by decide⟩
private def guard : Formula := .eqEE (.reg r) (.reg s)
private def prog (i : Value) : Stmt :=
  .seq (.write x .relaxed (.val i)) (.seq (.read r x .relaxed) (.read s x .relaxed))

private noncomputable def load (a : Reg) (d : Event) (u : Value) : Model :=
  readAlternatives [d] initThread a .relaxed x (fun _ => u) (fun _ => .tt)

private theorem single (a : Reg) (d : Event) (u : Value) :
    Read (load a d u) initThread a .relaxed x (fun _ => u) (fun _ => .tt) := by
  apply (readAlternatives_iff _ _ _ _ _ _ _).mpr
  simp [Exclusive, Formula.Tautology, Formula.tt, Formula.usedERegs, Formula.usedExprs]

private def edge (a b : Bool) (d e : Event) : Prop :=
  (d = 1 ∧ a = true ∨ d = 3 ∧ b = true) ∧ e = 2

private theorem irr (a b : Bool) (d : Event) : ¬ edge a b d d := by unfold edge; grind

private theorem trans (a b : Bool) {d e f : Event} (l : edge a b d e) (h : edge a b e f) :
    edge a b d f := ⟨l.1, h.2⟩

private def join (a b : Bool) (A B : Model) : Model := buildSeq A B (edge a b) (irr a b) (trans a b)
private noncomputable def pair (f : Event) (v : Value) : Model :=
  join false false (load r 1 1) (load s f v)
private def init (i : Value) : Model := literalWrites [0] initThread x i
private noncomputable def pref (i : Value) (f : Event) (v : Value) : Model :=
  join false false (init i) (pair f v)
private def store (k : Bool) : Model := optionalLiteral 2 initThread y 1 k
private def suffix (k : Bool) : Model := buildBranch (store k) (store k) Model.init guard
private noncomputable def result (i : Value) (f : Event) (v : Value) (k a b : Bool) : Model :=
  join a b (pref i f v) (suffix k)

private theorem both (f : Event) (v : Value) :
    Seq (pair f v) (load r 1 1) (load s f v) ↔ (f = 1 → v = 1) := by
  have l := single r 1 1
  have h := single s f v
  rw [pair, join, buildSeq_iff (read_wf l) (read_wf h)]
  have left : (load r 1 1).events = [1] := rfl
  have right : (load s f v).events = [f] := rfl
  simp [left, right, l.dep, h.dep, edge]
  by_cases e : f = 1
  · subst f
    simp [l.label 1 List.mem_cons_self, h.label 1 List.mem_cons_self, eq_comm]
  · simp [e, Ne.symm e]

private noncomputable def reads (f : Event) (v : Value) (matchVal : f = 1 → v = 1) :
    TwoReads initThread r s x 1 f (pair f v) :=
  ⟨_, _, _, _, _, _, single r 1 1, single s f v,
    fun _ => List.mem_singleton, fun _ => List.mem_singleton, (both f v).mpr matchVal⟩

private theorem br (k : Bool) : Branch (suffix k) (store k) Model.init guard := by
  have wf : (store k).WF := write_wf (optionalLiteral_write _ _ _ _ _)
  have h := seq_init_right wf
  exact (buildBranch_iff wf (skip_wf skip_init) rfl).mpr ⟨h.union, h.labels⟩

private theorem run (i : Value) (f : Event) (v : Value) (k a b : Bool)
    (names : f = 1 ∨ f = 3) (ok : f = 1 → v = 1) :
    Seq (pref i f v) (init i) (pair f v) ∧
    Denotes initThread (prog i) (pref i f v) ∧ (pref i f v).Complete ∧
    Seq (result i f v k a b) (pref i f v) (suffix k) ∧
    ((result i f v k a b).Complete ↔ if k then
      v = 1 ∧ (f = 1 ∨ i = 1 ∨ (a = true ∧ b = true)) else v ≠ 1) := by
  let t := reads f v ok
  have wi : Write (init i) initThread x (.val i) .relaxed (fun _ => i) :=
    optionalLiteral_write 0 initThread x i true
  have full : (init i).Complete := literal_complete _ _ _ _
  have p : (pair f v).events = [1, f] := rfl
  have l : (pref i f v).events = [0, 1, f] := rfl
  have z : (suffix k).events = if k then [2] else [] := by cases k <;> rfl
  have seq : Seq (pref i f v) (init i) (pair f v) := by
    rw [pref, join, buildSeq_iff full.wf t.seq.wf]
    have j : (init i).events = [0] := rfl
    have free (d e : Event) : ¬ (pair f v).dep d e := by simp [pair, join, buildSeq_dep, edge]
    have ne : 0 ≠ f := by grind
    simp [j, p, ne, free, wi.dep, edge]
  have weak (m : Reg) (d : Event) (u : Value) : ((load m d u).pre d).Equiv (.q x) := by
    intro w; simp [load, readAlternatives, Model.ofNamed]
  obtain ⟨den, complete⟩ := TwoReads.initialized t wi full seq (weak r 1 1) (weak s f v)
  have out : Seq (result i f v k a b) (pref i f v) (suffix k) := by
    rw [result, join, buildSeq_iff complete.wf (br k).wf]
    have free (d e : Event) : ¬ (pref i f v).dep d e := by simp [pref, join, buildSeq_dep, edge]
    have ne : f ≠ 2 := by grind
    cases k <;> simp [l, z, free, ne, edge, dep_irrefl]
  refine ⟨seq, den, complete, out, ?_⟩
  rw [TwoReads.store_iff t (by decide) (by decide) wi full seq complete (br k) skip_init out]
  have u : t.u 1 = 1 := rfl
  have val : t.v f = v := rfl
  rw [u, val]
  cases k
  · simp [eq_comm]
  · rcases names with rfl | rfl <;> simp [result, join, buildSeq_dep, edge, l, z, eq_comm]

-- The shared name occurs twice in the list and once in the carrier.
-- This same result also denotes the unguarded store after the two reads.
example : let P := result 0 1 1 true false false
    P.events = [0, 1, 1, 2] ∧ (∀ d e, ¬ P.dep d e) ∧ P.Complete ∧
    Denotes initThread (.seq (prog 0) (.write y .relaxed (.val 1))) P := by
  obtain ⟨seq, den, _, out, test⟩ := run 0 1 1 true false false (.inl rfl) (fun _ => rfl)
  have wi := optionalLiteral_write 0 initThread x 0 true
  have same := TwoReads.shared_then (reads 1 1 (fun _ => rfl)) wi
    (literal_complete _ _ _ _) seq (br true) skip_init out
  exact ⟨rfl, by simp [result, join, buildSeq_dep, edge], test.mpr (by decide),
    .seq den (literal_store 2 initThread y 1) same⟩

-- Neither edge alone suffices. A matching initializer removes both requirements.
example (a b : Bool) : (result 0 3 1 true a b).Complete ↔ a = true ∧ b = true := by
  simpa using (run 0 3 1 true a b (.inr rfl) (by simp)).2.2.2.2

example : (result 1 3 1 true false false).Complete :=
  (run 1 3 1 true false false (.inr rfl) (by simp)).2.2.2.2.mpr (by decide)

-- Mismatched labels exclude the shared name. For distinct names they
-- require the empty WRITE and admit skip without any edges.
example : ¬ Seq (pair 1 9) (load r 1 1) (load s 1 9) := by rw [both]; decide

example (k a b : Bool) : (result 0 3 9 k a b).Complete ↔ k = false := by
  rw [(run 0 3 9 k a b (.inr rfl) (by simp)).2.2.2.2]
  cases k <;> simp

-- Label consistency accepts the independent guard. A world with event
-- registers 0 and 1 disproves tautology after initialization to 0.
example : let L := pair 3 1
    let p := L.transform (fun _ => False) guard
    L.Consistent p ∧ ∃ w, ¬ p.Holds (afterInit w x 0) := by
  let t := reads 3 1 (by simp)
  refine ⟨(TwoReads.consistent_iff t (by decide) _).mpr rfl, ?_⟩
  let w : World := ⟨fun _ => 0, fun _ => 0, fun e => if e = 1 then 0 else 1, fun _ => false⟩
  refine ⟨w, ?_⟩
  rw [TwoReads.transform t]
  have val : t.v 3 = 1 := rfl
  simp [val, guard, Formula.Holds, Formula.eval, Expr.eval, w, afterInit,
    World.setQ, World.setLoc, World.setReg, show s ≠ r by decide]

-- If the program reuses the same register, even distinct event names
-- cannot make this equality test false.
example {L : Model} (t : TwoReads initThread r r x 1 3 L) (D : EventSet) :
    (L.transform D (.eqEE (.reg r) (.reg r))).Tautology := by
  intro w
  rw [TwoReads.transform t]
  simp [Formula.Holds, Formula.eval, Expr.eval]

example (D : EventSet) (p : Formula) :
    ((pair 1 1).transform D p).Equiv ((load r 1 1).transform D (p.substReg s (.reg r))) :=
  TwoReads.shared_transform (reads 1 1 (fun _ => rfl)) rfl D p

example {B L : Model} (h : Assign B s (.reg r)) (seq : Seq L (load r 1 1) B) :
    Denotes initThread (.seq (.read r x .relaxed) (.read s x .relaxed)) L :=
  redundant_read_single (single r 1 1) (fun _ => List.mem_singleton) (fun _ => Iff.rfl) h seq

example : ¬ ∀ P, Denotes initThread (.seq (.read r x .relaxed) (.assign s (.reg r))) P →
    Denotes initThread (.seq (.read r x .relaxed) (.read s x .relaxed)) P := by
  obtain ⟨P, _, _, _, den, no⟩ := redundant_read_obstruction initThread r s x
  exact fun all => no (all P den)

example (L : Model) (p q : Formula) (h : (Formula.q x).Entails p) : L.Consistent (p.disj q) :=
  lconsistent_disj L (.inl (lconsistent_mori L h (q_lconsistent L x)))

end Silmaril.Semantics.PwT
