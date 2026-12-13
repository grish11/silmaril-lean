module

import Silmaril.Semantics.PwT.DraftAssoc.Thms
import Silmaril.Semantics.PwT.DraftInit.Thms

/-! Rebracketing at a literal store, and a disjoint counterexample. -/

namespace Silmaril.Semantics.PwT

-- Literal stores preserve false. No restriction on overlap beyond
-- the two SeqOn judgments is necessary.
example {a : DraftRead} {P A C : Model} (α : ThreadId) (h : Event) (i : Value) :
    let B := a.initWrite α h i
    (∃ AB, a.SeqOn AB A B ∧ a.SeqOn P AB C) ↔ (∃ BC, a.SeqOn BC B C ∧ a.SeqOn P A BC) := by
  apply DraftRead.assoc_strict_middle
  intro w _
  simp [DraftRead.initWrite_eval]

-- Two literal writes also satisfy the stronger all-name reading.
example {a : DraftRead} {P C : Model} (α : ThreadId) (h k : Event) (i : Value)
    (hi : i ∈ a.values) :
    let A := a.initWrite α h i
    let B := a.initWrite α k 0
    (∃ AB, a.SeqTotal AB A B ∧ a.SeqTotal P AB C) ↔ (∃ BC, a.SeqTotal BC B C ∧ a.SeqTotal P A BC) := by
  apply DraftRead.assoc_total
  · intro w _; simp [DraftRead.initWrite_eval]
  · intro w _; simp [DraftRead.initWrite_eval]
  · exact fun e he _ _ w dom _ => .inl ((a.initWrite_complete α h i hi).pre e he w dom)

-- If no name belongs exclusively to A, strictness is unnecessary.
example {a : DraftRead} {P A B C AB : Model} (ab : a.SeqOn AB A B) (l : a.SeqOn P AB C)
    (shared : ∀ e ∈ A.events, e ∈ B.events ∨ e ∈ C.events) :
    ∃ BC, a.SeqOn BC B C ∧ a.SeqOn P A BC :=
  (ab.assoc_right_iff l).mpr (fun e he nb nc => ((shared e he).elim nb nc).elim)

private def x : Loc := ⟨1, by decide⟩
private def y : Loc := ⟨2, by decide⟩
private def r : Reg := ⟨3, by decide⟩
private def rule (e : Event) (z : Loc) : DraftRead where
  values := [0, 1]
  zero := by decide
  one := by decide
  events := [e]
  r := r
  x := z
  mode := .relaxed
  readMode := .inl rfl
  value := fun _ => 0
  inRange := by simp
  guard := fun _ => .tt

private noncomputable def load (e : Event) (z : Loc) :=
  (rule e z).named initThread (fun _ _ => False) (fun _ h => h) (fun h _ => h)

private theorem rd (e : Event) (z : Loc) : (rule e z).Result initThread (load e z) := by
  have raw : (rule e z).Clauses initThread (load e z) :=
    (DraftRead.clauses_named_iff _ _ _ _ _).mpr
      ⟨by simp [DraftRead.ExclusiveOn, rule], fun _ _ => rfl⟩
  exact raw.result_iff.mpr (by simp [DraftRead.Active, rule])

private def a := rule 0 x
private noncomputable def A := load 0 x
private noncomputable def B := load 1 y
private def C := a.initWrite initThread 2 0

private def pair (L R : Model) :=
  DraftRead.buildOn L R (fun _ _ => False) (fun _ h => h) (fun h _ => h)

private noncomputable def left := pair (pair A B) C
private noncomputable def right := pair A (pair B C)

private theorem lawB : a.LawsOn B := by
  have b := (rd 1 y).lawsOn
  exact ⟨b.outside, b.conj, b.disj, b.mono, b.index, b.term⟩

private theorem joined {L R : Model} (wl : a.LawsOn L) (wr : a.LawsOn R)
    (apart : ∀ e ∈ L.events, e ∉ R.events)
    (noL : ∀ d e, ¬ L.dep d e) (noR : ∀ d e, ¬ R.dep d e) :
    a.SeqOn (pair L R) L R :=
  (DraftRead.buildOn_iff wl wr _ _ _).mpr
    ⟨fun e h k => (apart e h k).elim, fun d _ e _ => iff_of_false id (noL d e),
     fun d _ e _ => iff_of_false id (noR d e)⟩

private theorem noLoad (e : Event) (z : Loc) (d f : Event) : ¬ (load e z).dep d f :=
  fun ⟨_, _, h⟩ => h

private theorem noPair (L R : Model) (d e : Event) : ¬ (pair L R).dep d e :=
  fun ⟨_, _, h⟩ => h

private theorem noStore (d e : Event) : ¬ C.dep d e := by
  intro de
  obtain ⟨hd, he⟩ := dep_support C de
  rw [List.mem_singleton.mp hd, List.mem_singleton.mp he] at de
  exact dep_irrefl C 2 de

private theorem ab : a.SeqOn (pair A B) A B :=
  joined (rd 0 x).lawsOn lawB (by change ∀ e ∈ [0], e ∉ [1]; simp) (noLoad 0 x) (noLoad 1 y)

private theorem bc : a.SeqOn (pair B C) B C :=
  joined lawB (a.initWrite_complete _ _ _ a.zero).laws
    (by change ∀ e ∈ [1], e ∉ [2]; simp) (noLoad 1 y) noStore

private theorem l : a.SeqOn left (pair A B) C :=
  joined ab.lawsOn bc.right (by change ∀ e ∈ [0, 1], e ∉ [2]; simp) (noPair A B) noStore

private theorem t : a.SeqOn right A (pair B C) :=
  joined ab.left bc.lawsOn (by change ∀ e ∈ [0], e ∉ [1, 2]; simp) (noLoad 0 x) (noPair B C)

-- A sees Qx false. B sees Qy true and an event register of 1
-- inconsistent with its load label 0. Both guards are tt.
private def w : World := ⟨fun _ => 0, fun _ => 0, fun e => if e = 1 then 1 else 0, fun z => z == y⟩

private theorem dom : a.InDomain w := by
  simp [a, rule, DraftRead.InDomain, w]
  grind

private theorem evalA (D : EventSet) (p : Formula) :
    (A.transform D p).Holds w ↔ p.Holds (w.setReg r 0) := by
  change ((rule 0 x).transform D p).Holds w ↔ _
  rw [DraftRead.holds_transform]
  simp [DraftRead.Requires, DraftRead.Active, DraftRead.pre, rule, w, x, y]

private theorem evalB (D : EventSet) : (B.transform D .ff).Holds (w.setReg r 0) := by
  change ((rule 1 y).transform D .ff).Holds _
  rw [DraftRead.holds_transform]
  simp [DraftRead.Requires, DraftRead.Active, DraftRead.pre, rule, w, World.setReg, y]
  rfl

private theorem obstruction (P : Model) : ¬ a.Absorbs P A B C := by
  intro absorb
  let D := DraftRead.eventIndex P 0
  have extra := (evalA D (B.transform D .ff)).mpr (evalB D)
  rcases absorb 0 (by decide) (by decide) (by decide) w dom extra with pre | f
  · exact (show ¬ (A.pre 0).Holds w by change false ≠ true; decide) pre
  · exact holds_ff _ ((evalA D .ff).mp f)

-- Three disjoint names and empty order. The two results agree on
-- S4 and S5 but disagree on the first read's precondition.
example : (∀ D p, a.EquivOn (left.transform D p) (right.transform D p)) ∧
    a.EquivOn left.termination right.termination ∧ a.InDomain w ∧
    (left.pre 0).Holds w ∧ ¬ (right.pre 0).Holds w := by
  obtain ⟨tr, term⟩ := ab.rebracket_effects l bc t
  refine ⟨tr, term, dom, ?_, ?_⟩
  · rw [l.pre 0 (by decide) w dom, DraftRead.seqCondition, holds_disj]
    right
    rw [l.right.outside 0 (by decide), ab.transform _ _ w dom, seqFamily, Function.comp_apply, evalA]
    exact evalB _
  · rw [t.pre 0 (by decide) w dom, DraftRead.seqCondition, holds_disj, bc.outside 0 (by decide), evalA]
    simp only [holds_ff, or_false]
    change false ≠ true
    decide

-- Choosing any other intermediate with these fixed leaves cannot
-- restore either exact result.
example : (¬ ∃ BC, a.SeqOn BC B C ∧ a.SeqOn left A BC) ∧
    (¬ ∃ AB, a.SeqOn AB A B ∧ a.SeqOn right AB C) := by
  rw [ab.assoc_right_iff l, bc.assoc_left_iff t]
  exact ⟨obstruction left, obstruction right⟩

end Silmaril.Semantics.PwT
