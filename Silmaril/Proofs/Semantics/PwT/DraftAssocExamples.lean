module

import Silmaril.Semantics.PwT.DraftAssoc.Thms
import Silmaril.Semantics.PwT.DraftObservation.Thms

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

private theorem noWrite (M : Model) (k : Event) (hk : M.events = [k]) (d e : Event) : ¬ M.dep d e := by
  intro de
  obtain ⟨hd, he⟩ := dep_support M de
  simp only [hk, List.mem_singleton] at hd he
  rw [hd, he] at de
  exact dep_irrefl M k de

private theorem noStore (d e : Event) : ¬ C.dep d e := noWrite C 2 rfl d e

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

private theorem singletonPre : (left.pre 0).Holds w := by
  rw [l.pre 0 (by decide) w dom, DraftRead.seqCondition, holds_disj]
  right
  rw [l.right.outside 0 (by decide), ab.transform _ _ w dom, seqFamily, Function.comp_apply, evalA]
  exact evalB _

-- Three disjoint names and empty order. The two results agree on
-- S4 and S5 but disagree on the first read's precondition.
example : (∀ D p, a.EquivOn (left.transform D p) (right.transform D p)) ∧
    a.EquivOn left.termination right.termination ∧ a.InDomain w ∧
    (left.pre 0).Holds w ∧ ¬ (right.pre 0).Holds w := by
  obtain ⟨tr, term⟩ := ab.rebracket_effects l bc t
  refine ⟨tr, term, dom, ?_, ?_⟩
  · exact singletonPre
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

-- The singleton counterexample cannot itself witness all-name S3.
example : ¬ ∃ P, a.SeqTotal P B C := by
  rintro ⟨_, s, all⟩
  have strict := s.all_names_iff.mp all
  have next : a.InDomain (w.setReg r 0) := by
    refine ⟨dom.1, ?_, dom.2.2⟩
    simp [World.setReg, w, a, rule]
  exact holds_ff _ ((strict _ next).mp (evalB _))

/-! ## A counterexample with all four binary steps satisfying total S3 -/

-- Select the label opposite to the local value in {0,1}. At the
-- empty index R4 admits either the label or the local value.
private def opposite (n : Event) (z : Loc) : DraftRead :=
  { rule n z with
    events := [n, n + 1]
    value := fun e => if e = n then 0 else 1
    inRange := by simp [rule]
    guard := fun e => if e = n then (Formula.eqLE z (.val 0)).neg else .eqLE z (.val 0) }

private noncomputable def two (n : Event) (z : Loc) :=
  (opposite n z).named initThread (fun _ _ => False) (fun _ h => h) (fun h _ => h)

private theorem twoResult (n : Event) (z : Loc) : (opposite n z).Result initThread (two n z) := by
  have raw : (opposite n z).Clauses initThread (two n z) :=
    (DraftRead.clauses_named_iff _ _ _ _ _).mpr
      ⟨by simp [DraftRead.ExclusiveOn, opposite], by simp [opposite]; exact ⟨rfl, rfl⟩⟩
  exact raw.result_iff.mpr (by intro v _; simp [DraftRead.Active, opposite]; grind)

private theorem twoLaw (n : Event) (z : Loc) : a.LawsOn (two n z) := by
  have b := (twoResult n z).lawsOn
  exact ⟨b.outside, b.conj, b.disj, b.mono, b.index, b.term⟩

private theorem emptyStrict (n : Event) (z : Loc) :
    a.EquivOn ((two n z).transform (fun _ => False) .ff) .ff := by
  intro v dv
  change ((opposite n z).transform _ .ff).Holds v ↔ _
  rw [DraftRead.holds_transform]
  have loc := dv.1 z
  have first := dv.2.2 n
  have second := dv.2.2 (n + 1)
  simp [a, rule] at loc first second
  simp [DraftRead.Requires, DraftRead.Active, DraftRead.pre, opposite, rule,
    Formula.Holds, Formula.eval, Expr.eval]
  grind

private noncomputable def X := two 0 x
private noncomputable def Y := two 3 y
private noncomputable def L := pair (pair X Y) C
private noncomputable def R := pair X (pair Y C)

private theorem noTwo (n : Event) (z : Loc) (d e : Event) : ¬ (two n z).dep d e :=
  fun ⟨_, _, h⟩ => h

private theorem xy : a.SeqTotal (pair X Y) X Y := by
  have s := joined (twoLaw 0 x) (twoLaw 3 y)
    (by change ∀ e ∈ [0, 1], e ∉ [3, 4]; simp) (noTwo 0 x) (noTwo 3 y)
  exact ⟨s, s.all_names_iff.mpr (emptyStrict 0 x)⟩

private theorem yc : a.SeqTotal (pair Y C) Y C := by
  have s := joined (twoLaw 3 y) bc.right
    (by change ∀ e ∈ [3, 4], e ∉ [2]; simp) (noTwo 3 y) noStore
  exact ⟨s, s.all_names_iff.mpr (emptyStrict 3 y)⟩

private theorem totalLeft : a.SeqTotal L (pair X Y) C := by
  have s := joined xy.1.lawsOn yc.1.right
    (by change ∀ e ∈ [0, 1, 3, 4], e ∉ [2]; simp) (noPair X Y) noStore
  refine ⟨s, s.all_names_iff.mpr ?_⟩
  intro v dv
  rw [xy.1.transform _ _ v dv, seqFamily, Function.comp_apply,
    xy.1.left.transport (C := fun _ => False) (D := fun _ => False)
      (fun _ _ => Iff.rfl) (yc.1.all_names_iff.mp yc.2) v dv]
  exact xy.1.all_names_iff.mp xy.2 v dv

private theorem totalRight : a.SeqTotal R X (pair Y C) := by
  have s := joined xy.1.left yc.1.lawsOn
    (by change ∀ e ∈ [0, 1], e ∉ [3, 4, 2]; simp) (noTwo 0 x) (noPair Y C)
  exact ⟨s, s.all_names_iff.mpr (emptyStrict 0 x)⟩

-- At w the active names are 1 and 4, each labelled 1. Name 4
-- alone disagrees with its label. Including it in D makes R4 vacuous.
private theorem evalX (D : EventSet) (p : Formula) :
    (X.transform D p).Holds w ↔ p.Holds (w.setReg r 1) := by
  change ((opposite 0 x).transform D p).Holds w ↔ _
  rw [DraftRead.holds_transform]
  simp [DraftRead.Requires, DraftRead.Active, DraftRead.pre, opposite, rule, w,
    Formula.Holds, Formula.eval, Expr.eval, x, y]

private theorem evalY (D : EventSet) (mem : D 4) : (Y.transform D .ff).Holds (w.setReg r 1) := by
  change ((opposite 3 y).transform D .ff).Holds _
  rw [DraftRead.holds_transform]
  simp [DraftRead.Requires, DraftRead.Active, DraftRead.pre, opposite, rule, w,
    World.setReg, Formula.Holds, Formula.eval, Expr.eval, mem, y]
  rfl

private theorem failsAbsorption (P : Model) (mem : DraftRead.eventIndex P 1 4) :
    ¬ a.Absorbs P X Y C := by
  intro absorb
  let D := DraftRead.eventIndex P 1
  have extra := (evalX D (Y.transform D .ff)).mpr (evalY D mem)
  rcases absorb 1 (by decide) (by decide) (by decide) w dom extra with pre | f
  · exact (show ¬ (X.pre 1).Holds w by change false ≠ true; decide) pre
  · exact holds_ff _ ((evalX D .ff).mp f)

private theorem totalPre : (L.pre 1).Holds w := by
  rw [totalLeft.2 1 w dom, DraftRead.seqCondition, holds_disj]
  right
  rw [totalLeft.1.right.outside 1 (by decide), xy.1.transform _ _ w dom, seqFamily, Function.comp_apply, evalX]
  exact evalY _ (by change 4 ∈ [0, 1, 3, 4]; decide)

-- Both bracketings exist with total S3 and agree on S4 and S5.
-- Their S3 preconditions at the first active read differ.
example : a.SeqTotal (pair X Y) X Y ∧ a.SeqTotal L (pair X Y) C ∧
    a.SeqTotal (pair Y C) Y C ∧ a.SeqTotal R X (pair Y C) ∧
    (∀ D p, a.EquivOn (L.transform D p) (R.transform D p)) ∧
    a.EquivOn L.termination R.termination ∧ a.InDomain w ∧
    (L.pre 1).Holds w ∧ ¬ (R.pre 1).Holds w := by
  obtain ⟨tr, term⟩ := xy.1.rebracket_effects totalLeft.1 yc.1 totalRight.1
  refine ⟨xy, totalLeft, yc, totalRight, tr, term, dom, ?_, ?_⟩
  · exact totalPre
  · rw [totalRight.2 1 w dom, DraftRead.seqCondition, holds_disj, yc.1.outside 1 (by decide), evalX]
    simp only [holds_ff, or_false]
    change false ≠ true
    decide

-- Even allowing a carrier-only replacement intermediate cannot
-- recover the same final model with these fixed leaves.
example : (¬ ∃ M, a.SeqOn M Y C ∧ a.SeqOn L X M) ∧
    (¬ ∃ M, a.SeqOn M X Y ∧ a.SeqOn R M C) := by
  rw [xy.1.assoc_right_iff totalLeft.1, yc.1.assoc_left_iff totalRight.1]
  constructor <;> apply failsAbsorption <;> change 4 ∈ [0, 1, 3, 4, 2] <;> decide

/-! ## Existential statement sets in the relaxed fragment -/

private def readX := a.Reads initThread r x
private def readY := a.Reads initThread r y
private def storeX := a.Stores initThread x 0

private theorem firstOne : readX A := ⟨rule 0 x, fun _ => Iff.rfl, rfl, rfl, rfl, rd 0 x⟩
private theorem secondOne : readY B := ⟨rule 1 y, fun _ => Iff.rfl, rfl, rfl, rfl, rd 1 y⟩
private theorem firstTwo : readX X := ⟨opposite 0 x, fun _ => Iff.rfl, rfl, rfl, rfl, twoResult 0 x⟩
private theorem secondTwo : readY Y := ⟨opposite 3 y, fun _ => Iff.rfl, rfl, rfl, rfl, twoResult 3 y⟩

private theorem store_mem : storeX C := a.initWrite_stores initThread 2 0 a.zero

-- The original singleton example separates the carrier interpretation
-- even if the alternative bracketing chooses new leaf witnesses.
example : DraftRead.seqSet a.SeqOn (DraftRead.seqSet a.SeqOn readX readY) storeX left ∧
    ¬ DraftRead.seqSet a.SeqOn readX (DraftRead.seqSet a.SeqOn readY storeX) left := by
  refine ⟨⟨_, C, ⟨A, B, firstOne, secondOne, ab⟩, store_mem, l⟩, ?_⟩
  intro rightMem
  have q := DraftRead.read_read_store_pre (x := x) (y := y) (by decide) rightMem
    (e := 0) (v := 0) (by decide) rfl dom singletonPre
  exact (show ¬ w.q x by decide) q

-- The same named result L separates the statement sets for each
-- interpretation. All three leaves and the intermediate may vary.
example : ∀ seq ∈ [a.SeqOn, a.SeqTotal],
    DraftRead.seqSet seq (DraftRead.seqSet seq readX readY) storeX L ∧
      ¬ DraftRead.seqSet seq readX (DraftRead.seqSet seq readY storeX) L := by
  have leftMem : DraftRead.seqSet a.SeqTotal (DraftRead.seqSet a.SeqTotal readX readY) storeX L :=
    ⟨_, C, ⟨X, Y, firstTwo, secondTwo, xy⟩, store_mem, totalLeft⟩
  exact DraftRead.read_read_store_separates (x := x) (y := y) (by decide) leftMem
    (e := 1) (v := 1) (by decide) rfl dom totalPre (by decide)

/-! ## What survives initialization and agreement with the labels? -/

private theorem leftOne : DraftRead.Bracketed a.SeqOn left A B C := .inl ⟨_, ab, l⟩
private theorem rightOne : DraftRead.Bracketed a.SeqOn right A B C := .inr ⟨_, bc, t⟩
private theorem leftTwo : DraftRead.Bracketed a.SeqTotal L X Y C := .inl ⟨_, xy, totalLeft⟩
private theorem rightTwo : DraftRead.Bracketed a.SeqTotal R X Y C := .inr ⟨_, yc, totalRight⟩

example : ¬ a.CompleteOn left ∧ ¬ a.CompleteOn right ∧ ¬ a.CompleteOn L ∧ ¬ a.CompleteOn R :=
  ⟨leftOne.incomplete firstOne secondOne store_mem, rightOne.incomplete firstOne secondOne store_mem,
    leftTwo.of_total.incomplete firstTwo secondTwo store_mem, rightTwo.of_total.incomplete firstTwo secondTwo store_mem⟩

example : ∃ u, a.InDomain u ∧ u.q x ∧ u.q y ∧ X.Agrees u ∧ Y.Agrees u :=
  leftTwo.of_total.agree_exists firstTwo secondTwo

example {u : World} (du : a.InDomain u) (ax : X.Agrees u) (ay : Y.Agrees u) (e : Event) :
    (L.pre e).Holds u ↔ (R.pre e).Holds u :=
  DraftRead.Bracketed.pre_agree firstTwo secondTwo leftTwo.of_total rightTwo.of_total du (.inr ax) (.inr ay) e

example {T : Model} {i j : Value} (init : a.Prefix initThread x y i j T L) : ¬ a.CompleteOn T :=
  leftTwo.total_incomplete firstTwo secondTwo store_mem (by decide) init

private def wx := a.initWrite initThread 3 0
private def wy := (rule 1 y).initWrite initThread 4 0
private def before (P : Model) := pair wx (pair wy P)

private theorem one : (∃! e, e ∈ A.events) ∧ (∃! e, e ∈ B.events) :=
    ⟨⟨0, by decide, fun _ h => List.mem_singleton.mp h⟩, ⟨1, by decide, fun _ h => List.mem_singleton.mp h⟩⟩

private theorem lawY : a.LawsOn wy := by
  have law := ((rule 1 y).initWrite_complete initThread 4 0 a.zero).laws
  exact ⟨law.outside, law.conj, law.disj, law.mono, law.index, law.term⟩

private theorem prefixed {P : Model} (laws : a.LawsOn P) (es : P.events = [0, 1, 2])
    (no : ∀ d e, ¬ P.dep d e) : a.Prefix initThread x y 0 0 (before P) P := by
  have sy := joined lawY laws (by change ∀ e ∈ [4], e ∉ P.events; simp [es]) (noWrite wy 4 rfl) no
  have sx := joined (a.initWrite_complete initThread 3 0 a.zero).laws sy.lawsOn
    (by change ∀ e ∈ [3], e ∉ 4 :: P.events; simp [es]) (noWrite wx 3 rfl) (noPair wy P)
  exact ⟨a.zero, a.zero, 3, 4, _, sx, sy⟩

private theorem pair_transform (U V : Model) :
    (pair U V).transform = seqFamily U.transform V.transform := rfl

private theorem pair_label (U V : Model) (e : Event) :
    (pair U V).label e = if e ∈ U.events then U.label e else V.label e :=
  buildSeq_label U V (fun _ _ => False) (fun _ h => h) (fun h _ => h) e

-- Complete named results on both sides, with the same ordinary
-- observations, transformer and finite-domain logical fields.
example : a.Prefix initThread x y 0 0 (before left) left ∧
    a.Prefix initThread x y 0 0 (before right) right ∧
    a.CompleteOn (before left) ∧ a.CompleteOn (before right) ∧
    (before left).events = (before right).events ∧ Projects (before left) (before right) ∧
    (∀ e, a.EquivOn ((before left).pre e) ((before right).pre e)) ∧
    (before left).transform = (before right).transform ∧
    a.EquivOn (before left).termination (before right).termination := by
  have pl := prefixed l.lawsOn rfl (noPair _ _)
  have pr := prefixed t.lawsOn rfl (noPair _ _)
  have store := a.initWrite_complete initThread 2 0 a.zero
  have cl := (leftOne.initialized_iff firstOne secondOne store_mem (by decide) pl store).mpr one
  have cr := (rightOne.initialized_iff firstOne secondOne store_mem (by decide) pr store).mpr one
  refine ⟨pl, pr, cl, cr, rfl, ⟨fun _ h => h, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro e _
    simp only [before, left, right, pair_label, ab.union.events]
    grind
  · exact fun d _ e _ => iff_of_false (noPair _ _ d e) (noPair _ _ d e)
  · intro e u du
    by_cases he : e ∈ (before left).events
    · exact iff_of_true (cl.pre e he u du) (cr.pre e he u du)
    · rw [cl.laws.outside e he, cr.laws.outside e he]
  · simp only [before, left, right, pair_transform]
    rfl
  · exact fun u du => iff_of_true (cl.term u du) (cr.term u du)

-- Transfer the exact result of the right tree back to the left,
-- with fresh initializers and the original leaf models.
example : a.CompleteOn (before right) ∧ ∃ P L,
    a.Prefix initThread x y 0 0 (before right) P ∧ a.SeqOn L A B ∧ a.SeqOn P L C := by
  have init := prefixed t.lawsOn rfl (noPair _ _)
  have complete := (rightOne.initialized_iff firstOne secondOne store_mem (by decide)
    init (a.initWrite_complete initThread 2 0 a.zero)).mpr one
  exact ⟨complete, (DraftRead.complete_prefix_assoc firstOne secondOne store_mem (by decide)
    complete).mpr ⟨right, _, init, bc, t⟩⟩

-- Reuse the trailing store name for the x initializer and order
-- the y initializer before its load. Both trees admit the very same T.
example : ∃ T, a.CompleteOn T ∧ T.events = [2, 4, 0, 1, 2] ∧ T.dep 4 1 ∧
    (∃ P, a.Prefix initThread x y 0 0 T P ∧
      DraftRead.seqSet a.SeqOn (DraftRead.seqSet a.SeqOn readX readY) storeX P) ∧
    (∃ Q, a.Prefix initThread x y 0 0 T Q ∧
      DraftRead.seqSet a.SeqOn readX (DraftRead.seqSet a.SeqOn readY storeX) Q) := by
  let edge := fun d e : Event => d = 4 ∧ e = 1
  have irr : ∀ e, ¬ edge e e := by simp [edge]
  have trans : ∀ {d e f}, edge d e → edge e f → edge d f := fun h k => ⟨h.1, k.2⟩
  let M := DraftRead.buildOn wy left edge irr trans
  have sy : a.SeqOn M wy left := by
    apply (DraftRead.buildOn_iff lawY l.lawsOn edge irr trans).mpr
    refine ⟨?_, ?_, ?_⟩
    · change ∀ e ∈ [4], e ∈ [0, 1, 2] → _
      simp
    · intro d _ e he
      exact iff_of_false (by simp [edge, List.mem_singleton.mp he]) (noWrite wy 4 rfl d e)
    · intro d hd e _
      have no : d ≠ 4 := fun eq => (by decide : 4 ∉ left.events) (eq ▸ hd)
      exact iff_of_false (fun h => no h.1) (noPair _ _ d e)
  have pc := projects_trans (projects_right sy.union sy.labels) (projects_right l.union l.labels)
  have self : Projects M M := ⟨fun _ h => h, fun _ _ => rfl, fun _ _ _ _ => Iff.rfl⟩
  let T := DraftRead.buildOn C M M.dep (dep_irrefl M) (dep_trans M)
  have sx : a.SeqOn T C M := (DraftRead.buildOn_projects pc self l.right sy.lawsOn).1
  have init : a.Prefix initThread x y 0 0 T left := ⟨a.zero, a.zero, 2, 4, M, sx, sy⟩
  have complete := (leftOne.initialized_iff firstOne secondOne store_mem (by decide)
    init (a.initWrite_complete initThread 2 0 a.zero)).mpr one
  have de : M.dep 4 1 :=
    ⟨(sy.union.events 4).mpr (.inl (by decide)), (sy.union.events 1).mpr (.inr (by decide)), rfl, rfl⟩
  have mem : ∃ P, a.Prefix initThread x y 0 0 T P ∧
      DraftRead.seqSet a.SeqOn (DraftRead.seqSet a.SeqOn readX readY) storeX P :=
    ⟨left, init, _, C, ⟨A, B, firstOne, secondOne, ab⟩, store_mem, l⟩
  exact ⟨T, complete, rfl, ((sx.union.right 4 1).mpr de).2.2, mem,
    (DraftRead.complete_read_read_store_assoc (x := x) (y := y) (by decide) complete).mp mem⟩

end Silmaril.Semantics.PwT
