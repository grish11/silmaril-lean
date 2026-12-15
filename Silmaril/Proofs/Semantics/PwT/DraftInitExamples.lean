module

import Silmaril.Semantics.PwT.DraftInit.Thms
import Silmaril.Semantics.PwT.Examples.Thms
import Silmaril.Semantics.PwT.SelectedCopy.Thms

/-! Literal initialization and the effect of guarded R3. -/

namespace Silmaril.Semantics.PwT

private def x : Loc := ⟨1, by decide⟩
private def r : Reg := ⟨2, by decide⟩

private def one : DraftRead where
  values := [0, 1]
  zero := by decide
  one := by decide
  events := [5, 5]
  r := r
  x := x
  mode := .relaxed
  readMode := .inl rfl
  value := fun _ => 1
  inRange := by simp
  guard := fun _ => .tt

private noncomputable def load (a : DraftRead) : Model :=
  a.named initThread (fun _ _ => False) (fun _ h => h) (fun h _ => h)

private theorem single : one.Result initThread (load one) := by
  have raw : one.Clauses initThread (load one) := (DraftRead.clauses_named_iff _ _ _ _ _).mpr
    ⟨by simp [DraftRead.ExclusiveOn, one], fun _ _ => rfl⟩
  exact raw.result_iff.mpr (by simp [DraftRead.Active, one])

-- A repeated name still gives a single occurrence. Even a different
-- read label value is possible here. No fulfillment judgment is made.
example : let P := one.buildInit initThread 0 0 (load one) Nat.lt Nat.lt_irrefl Nat.lt_trans
    one.InitSeq initThread 0 0 (load one) P ∧ one.CompleteOn P ∧ P.dep 0 5 := by
  have s := (DraftRead.buildInit_iff single one.zero 0 Nat.lt Nat.lt_irrefl Nat.lt_trans).mpr
    ⟨by decide, by
      intro d hd e he
      change d ∈ [5, 5] at hd
      change e ∈ [5, 5] at he
      simp at hd he
      subst d; subst e
      simp [dep_irrefl]⟩
  refine ⟨s, s.complete_iff.mpr ?_, ?_⟩
  · change ∃! e, e ∈ [5, 5]
    exact ⟨5, by simp, by simp⟩
  · exact (buildSeq_dep _ _ Nat.lt Nat.lt_irrefl Nat.lt_trans 0 5).mpr
      ⟨by decide, by decide, show 0 < 5 by decide⟩

example : ¬ ∃ P, one.InitSeq initThread 5 0 (load one) P := by
  rw [DraftRead.initSeq_exists single one.zero]
  decide

-- Coverage on the finite domain suffices. The guard fails at x = 2.
-- Even the acquire termination condition is discharged here.
private def bounded : DraftRead :=
  { one with
    mode := .acquire
    readMode := .inr (.inl rfl)
    guard := fun _ => (Formula.eqLE x (.val 0)).disj (.eqLE x (.val 1)) }

example : (∃ P, bounded.InitSeq initThread 0 1 (load bounded) P ∧ bounded.CompleteOn P) ∧
    ¬ IsFamily (· ∈ bounded.events) bounded.transform := by
  have raw : bounded.Clauses initThread (load bounded) :=
    (DraftRead.clauses_named_iff _ _ _ _ _).mpr
      ⟨by simp [DraftRead.ExclusiveOn, bounded, one], fun _ _ => rfl⟩
  have active (w : World) : bounded.Active w ↔ w.loc x ∈ bounded.values := by
    simp [DraftRead.Active, bounded, one, Formula.Holds, Formula.eval, Expr.eval]
  have rd := raw.result_iff.mpr (fun w dom => (active w).mpr (dom.1 x))
  obtain ⟨P, s⟩ := (DraftRead.initSeq_exists rd bounded.one 0).mpr (by decide)
  refine ⟨⟨P, s, s.complete_iff.mpr ?_⟩, ?_⟩
  · change ∃! e, e ∈ [5, 5]
    exact ⟨5, by simp, by simp⟩
  · rw [bounded.isFamily_iff (by simp [Exclusive, bounded, one])]
    intro all
    let w : World := ⟨fun _ => 2, fun _ => 0, fun _ => 0, fun _ => false⟩
    have bad := (active w).mp (all w)
    simp [w, bounded, one] at bad

-- Two names and complementary guards. Both labels now match the
-- initializer. The formulas for R3 distinguish the two profiles.
private def splitRead : DraftRead :=
  { one with
    events := [5, 6]
    inRange := by simp [one]
    guard := fun e =>
      let p := Formula.eqEE (.reg r) (.val 0)
      if e = 5 then p else p.neg }

private noncomputable def coqLoad : Model :=
  readAlternatives splitRead.events initThread r .relaxed x splitRead.value splitRead.guard

private theorem coqRead : Read coqLoad initThread r .relaxed x splitRead.value splitRead.guard := by
  apply (readAlternatives_iff _ _ _ _ _ _ _).mpr
  refine ⟨by simp [Exclusive, splitRead, Formula.Satisfiable], ?_, ?_⟩
  · intro w; simp [splitRead]; grind
  · intro e; unfold splitRead; dsimp; split <;> rfl

private theorem splitResult : splitRead.Result initThread (load splitRead) := by
  have raw : splitRead.Clauses initThread (load splitRead) :=
    (DraftRead.clauses_named_iff _ _ _ _ _).mpr
      ⟨fun w _ e he f hf ge gf =>
        coqRead.exclusive e he f hf ⟨w, (holds_conj _ _ _).mpr ⟨ge, gf⟩⟩,
        fun e _ => coqRead.noERegs e⟩
  apply raw.result_iff.mpr
  intro w _
  obtain ⟨e, he, _⟩ := read_unique coqRead w
  exact ⟨e, he⟩

private noncomputable def draftPair : Model :=
  splitRead.buildInit initThread 0 1 (load splitRead) (fun _ _ => False) (fun _ h => h) (fun h _ => h)

private def store : Model := literalWrites [0] initThread x 1

private noncomputable def coqPair : Model :=
  buildSeq store coqLoad (fun _ _ => False) (fun _ h => h) (fun h _ => h)

private theorem coqSeq : Seq coqPair store coqLoad := by
  apply (buildSeq_iff (literal_complete _ _ _ _).wf (read_wf coqRead) _ _ _).mpr
  refine ⟨?_, ?_, fun d _ e _ => iff_of_false id (coqRead.dep d e)⟩
  · intro e he mem
    change e ∈ [0] at he
    change e ∈ [5, 6] at mem
    simp [List.mem_singleton.mp he] at mem
  · intro d hd e he
    rw [List.mem_singleton.mp hd, List.mem_singleton.mp he]
    exact iff_of_false id (dep_irrefl _ _)

private theorem coqComplete : coqPair.Complete := by
  refine ⟨coqSeq.wf, ?_, ?_⟩
  · intro e he w
    change e ∈ [0, 5, 6] at he
    simp at he
    rcases he with rfl | rfl | rfl
    · exact holds_tt w
    all_goals
      change (Formula.ff.disj (writePT x (.val 1) .tt (.q x))).Holds w
      simp [writePT, Formula.substQ, Formula.substLoc]
  · intro w
    change (Formula.tt.conj (writePT x (.val 1) .tt .tt)).Holds w
    simp [writePT, Formula.substQ, Formula.substLoc, Formula.tt]

-- Same core, different completeness. Changing the draft result order
-- cannot help for this read operand.
example : splitRead.InitSeq initThread 0 1 (load splitRead) draftPair ∧
    draftPair.core = coqPair.core ∧
    Denotes initThread (.seq (.write x .relaxed (.val 1)) (.read r x .relaxed)) coqPair ∧ coqPair.Complete ∧
    ∀ P, splitRead.InitSeq initThread 0 1 (load splitRead) P → ¬ splitRead.CompleteOn P := by
  refine ⟨?_, rfl, .seq (literal_store _ _ _ _) (.read coqRead) coqSeq, coqComplete, ?_⟩
  · apply (DraftRead.buildInit_iff splitResult splitRead.one 0 _ _ _).mpr
    exact ⟨by decide, fun d _ e _ => iff_of_false id (coqRead.dep d e)⟩
  · intro P s c
    obtain ⟨e, _, unique⟩ := s.complete_iff.mp c
    have bad : 5 = 6 := (unique 5 (by decide)).trans (unique 6 (by decide)).symm
    contradiction

end Silmaril.Semantics.PwT
