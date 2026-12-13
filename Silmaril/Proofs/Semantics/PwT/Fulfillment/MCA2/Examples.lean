module

import Silmaril.Semantics.PwT.Fulfillment.MCA2.Initialization.Thms
import Silmaril.Semantics.PwT.Copy.Thms

/-! A same-thread initialized sequence with a reversed reads-from edge.
The logical denotation is in the Coq profile. Both splits additionally
satisfy the printed MCA2 local RF and order clauses. -/

namespace Silmaril.Semantics.PwT.Fulfillment.MCA2

private def x : Loc := ⟨1, by decide⟩
private def y : Loc := ⟨2, by decide⟩
private def t : ThreadId := ⟨2, by decide⟩
private def w (m : Mode) (z : Loc) (v : Value) : Action := ⟨.store .plain m z v, t⟩
private def r (m : Mode) (z : Loc) (v : Value) : Action := ⟨.load false m z v, t⟩

-- Def. 4.1 differs from the Coq synchronization tests.
private theorem delay_checks :
    delays (w .relaxed x 0) (w .release y 1) = true ∧
    (w .relaxed x 0).syncDelays (w .release y 1) = false ∧
    delays (r .acquire x 0) (r .relaxed y 1) = true ∧
    (r .acquire x 0).syncDelays (r .relaxed y 1) = false ∧
    delays (r .relaxed x 0) (r .acquire x 1) = false ∧
    delays (w .relaxed x 0) (r .relaxed y 1) = false ∧
    delays (r .relaxed y 0) ⟨.fence .acquire, t⟩ = true ∧
    delays (w .sc x 0) (r .sc y 1) = true := by decide

private def init := literalWrites [0] t x 0
private def store := literalWrites [2] t x 1
-- Reuse just the singleton relaxed load from the copy API.
private def dest : Reg := ⟨3, by decide⟩
private def spec : Copy := ⟨t, dest, x, y, 1, 1⟩
private noncomputable def read := spec.load
private def writes := buildSeq init store Nat.lt Nat.lt_irrefl Nat.lt_trans
private noncomputable def P := buildSeq writes read Nat.lt Nat.lt_irrefl Nat.lt_trans

private def program : Stmt :=
  .seq (.seq (.write x .relaxed (.val 0)) (.write x .relaxed (.val 1))) (.read dest x .relaxed)

private def empty : RF := fun _ _ => False
private def rf : RF := fun d e => d = 2 ∧ e = 1

private theorem first : Seq writes init store := by
  refine (buildSeq_iff (literal_complete ..).wf (literal_complete ..).wf _ _ _).mpr ?_
  simp [literalWrites, Model.ofNamed, dep_irrefl]

private theorem second : Seq P writes read := by
  have hr := denotes_wf (Denotes.read spec.read)
  refine (buildSeq_iff first.wf hr _ _ _).mpr ?_
  constructor
  · change ∀ e ∈ [0, 2], e ∈ [1] → _
    simp
  constructor
  · intro d hd e he
    rw [writes, buildSeq_dep]
    exact ⟨fun de => ⟨hd, he, de⟩, fun h => h.2.2⟩
  · change ∀ d ∈ [1], ∀ e ∈ [1], d < e ↔ read.dep d e
    simp [dep_irrefl]

private theorem denotes : Denotes t program P :=
  .seq (.seq (literal_store ..) (literal_store ..) first) (.read spec.read) second

private theorem logical : P.Complete := by
  refine ⟨denotes_wf denotes, ?_, ?_⟩
  · intro e he world
    change e ∈ [0, 2, 1] at he
    simp at he
    rcases he with rfl | rfl | rfl <;> rfl
  · intro world; rfl

private theorem order (d e : Event) :
    P.dep d e ↔ d < 3 ∧ e < 3 ∧ d < e := by
  rw [P, buildSeq_dep]
  change (d ∈ [0, 2, 1] ∧ e ∈ [0, 2, 1] ∧ d < e) ↔ _
  simp; grind

private theorem domain :
    ∀ e ∈ P.events, ordinary (P.label e) = true ∧ (P.label e).thread = t ∧
      (P.label e).loc = some x := by
  intro e he
  change e ∈ [0, 2, 1] at he
  simp at he
  rcases he with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

private theorem common : Common P rf := by
  constructor
  · rintro _ _ ⟨rfl, rfl⟩
    exact (dep_support P ((order 1 2).mpr (by decide))).symm
  · exact fun ce de => ce.1.trans de.1.symm
  · rintro _ _ ⟨rfl, rfl⟩; rfl
  · rintro _ _ ⟨rfl, rfl⟩ c hc _
    change c ∈ [0, 2, 1] at hc
    simp at hc
    rcases hc with rfl | rfl | rfl
    · exact .inl (.inr ((order ..).mpr (by decide)))
    · exact .inl (.inl rfl)
    · exact .inr (.inl rfl)

private theorem cover : Covers P rf := by
  intro e he rd
  change e ∈ [0, 2, 1] at he
  simp at he
  rcases he with rfl | rfl | rfl
  · exact Bool.noConfusion rd
  · exact Bool.noConfusion rd
  · exact ⟨2, rfl, rfl⟩

private theorem first_rules : RespectsBoth empty init store empty empty ∧
    SequenceOrder writes init store empty := by
  refine ⟨?_, ?_, fun _ _ _ _ _ _ h => h.elim⟩
  · constructor <;> intro d e <;> simp [empty, restrict]
  · intro d hd e he _
    change d ∈ [0] at hd
    change e ∈ [2] at he
    simp at hd he
    subst d; subst e
    exact .inr (.inr ⟨by decide, by decide, by change 0 < 2; decide⟩)

private theorem second_rules : RespectsBoth rf writes read empty empty ∧
    SequenceOrder P writes read rf := by
  have a : S6a P writes read rf := by
    intro d hd e he _
    change d ∈ [0, 2] at hd
    change e ∈ [1] at he
    simp at hd he
    subst e
    rcases hd with rfl | rfl
    · exact .inr (.inr ((order ..).mpr (by decide)))
    · exact .inl ⟨rfl, rfl⟩
  refine ⟨?_, a, s6b_of_s6a second.labels common a⟩
  constructor <;> intro d e
  · change False ↔ (d ∈ [0, 2] ∧ e ∈ [0, 2]) ∧ d = 2 ∧ e = 1
    simp; grind
  · change False ↔ (d ∈ [1] ∧ e ∈ [1]) ∧ d = 2 ∧ e = 1
    simp; grind

private theorem distinction :
    Denotes t program P ∧ P.Complete ∧ Common P rf ∧ Covers P rf ∧
    (RespectsBoth empty init store empty empty ∧ SequenceOrder writes init store empty) ∧
    (RespectsBoth rf writes read empty empty ∧ SequenceOrder P writes read rf) ∧
    rf 2 1 ∧ P.dep 1 2 ∧ ¬ DelayOrder P writes read ∧ ¬ ∃ other, Complete P other := by
  refine ⟨denotes, logical, common, cover, first_rules, second_rules, ⟨rfl, rfl⟩,
    (order ..).mpr (by decide), ?_, ?_⟩
  · intro h
    have bound := h 2 (by decide) 1 (by decide) rfl
    simp [order] at bound
  · rintro ⟨other, h⟩
    obtain ⟨d, edge⟩ := h.covers 1 (by decide) rfl
    have lt := ((order ..).mp (h.edges.ordered edge)).2.2
    have eq : d = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt)
    subst d
    exact Bool.noConfusion (h.edges.matching edge)

-- P6a/b would reject this crossing in either orientation of a
-- parallel split, despite the identical thread tags.
private theorem no_parallel : ¬ ParallelOrder P writes read rf ∧ ¬ ParallelOrder P read writes rf := by
  have no : ¬ P.dep 2 1 := by simp [order]
  exact ⟨fun h => no (h.forward 2 (by decide) 1 (by decide) ⟨rfl, rfl⟩),
    fun h => no (h.backward 1 (by decide) 2 (by decide) ⟨rfl, rfl⟩)⟩

-- The initializer is also excluded by S6b alone, regardless of RF matching.
private theorem no_initial (other : RF) (s : S6b P writes read other) : ¬ other 0 1 :=
  excludes_earlier (d := 2) s (by decide) (by decide) rfl ((order ..).mpr (by decide))

private def word := [w .relaxed x 0, r .relaxed x 1, w .relaxed x 1]

-- Name order 0 < 1 < 2 is a full linearization. The only preceding
-- write carries 0. The matching store occurs after the read.
private theorem schedule_counterexample :
    P.core.IsLinearization word ∧
    ¬ ∃ i : Fin 3, i < 1 ∧ (word.get i).matchesRead (word.get (1 : Fin 3)) = true := by
  have support (e : Event) : e ∈ P.events ↔ e < 3 := by
    change e ∈ [0, 2, 1] ↔ e < 3
    simp; grind
  let names : Fin 3 ≃ Occurrence P.events :=
    { toFun := fun i => ⟨i.val, (support _).mpr i.isLt⟩
      invFun := fun e => ⟨e.val, (support _).mp e.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  constructor
  · refine ⟨names.trans P.index, ?_, ?_⟩
    · intro i
      change Fin 3 at i
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> rfl
    · intro i j lt
      exact ((order ..).mp ((dep_on P (names i) (names j)).mpr lt)).2.2
  · rintro ⟨i, lt, m⟩
    have eq : i = 0 := by omega
    subst i
    exact Bool.noConfusion m

/-! A separate finite-domain example with the draft's acquiring READ.
There is only the literal initializer and one name for the read. -/

private def acq : DraftRead where
  values := [0, 1]
  zero := by decide
  one := by decide
  events := [1]
  r := dest
  x := x
  mode := .acquire
  readMode := .inr (.inl rfl)
  value := fun _ => 1
  inRange := by simp
  guard := fun _ => .tt

private noncomputable def R := acq.named t Nat.lt Nat.lt_irrefl Nat.lt_trans
private noncomputable def Q := acq.buildInit t 2 1 R Nat.lt Nat.lt_irrefl Nat.lt_trans

private theorem draft_reversal :
    acq.InitSeq t 2 1 R Q ∧ acq.CompleteOn Q ∧ Common Q rf ∧ Covers Q rf ∧
    (RespectsBoth rf (acq.initWrite t 2 1) R empty empty ∧
      SequenceOrder Q (acq.initWrite t 2 1) R rf) ∧
    rf 2 1 ∧ Q.dep 1 2 ∧ ¬ M7 Q rf := by
  have raw : acq.Clauses t R := (DraftRead.clauses_named_iff ..).mpr
    ⟨by simp [DraftRead.ExclusiveOn, acq], fun _ _ => rfl⟩
  have rd := raw.result_iff.mpr (by simp [DraftRead.Active, acq])
  have s : acq.InitSeq t 2 1 R Q := (DraftRead.buildInit_iff rd acq.one 2 ..).mpr
    ⟨by decide, by change ∀ d ∈ [1], ∀ e ∈ [1], d < e ↔ R.dep d e; simp [dep_irrefl]⟩
  have full := s.complete_iff.mpr (show ∃! e, e ∈ [1] from ⟨1, by simp, by simp⟩)
  obtain ⟨com, cov⟩ := (init_rf_iff (rf := rf) s).mpr
    ⟨fun _ _ => rfl, by change ∀ d e, rf d e ↔ d = 2 ∧ e ∈ [1]; simp [rf]⟩
  have rev : Q.dep 1 2 := ⟨by decide, by decide, by change 1 < 2; decide⟩
  refine ⟨s, full, com, cov, init_local s com cov, ⟨rfl, rfl⟩, rev, ?_⟩
  intro m
  exact dep_irrefl Q 1 (dep_trans Q rev ((init_m7_iff s com cov).mp m 1 (by decide)))

end Silmaril.Semantics.PwT.Fulfillment.MCA2
