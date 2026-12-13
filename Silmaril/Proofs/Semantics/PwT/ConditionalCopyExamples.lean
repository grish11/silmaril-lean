module

import Silmaril.Semantics.PwT.ConditionalCopy.Thms

/-! Statement membership, coalescence, and a boundary of the §4.6 example. -/

namespace Silmaril.Semantics.PwT

private def x : Loc := ⟨1, by decide⟩
private def y : Loc := ⟨2, by decide⟩
private def r : Reg := ⟨3, by decide⟩

private def spec (u v : Value) : Copy := ⟨initThread, r, x, y, u, v⟩

private def possible (u v i k : Value) (b : Bool) : Prop :=
  ∃ (P : Model) (d e : Event), Denotes initThread (conditionalCopy r x y i k) P ∧
    P.Complete ∧ (spec u v).Observes P d e ∧ (P.dep d e ↔ b = true)

private theorem criterion (u v i k : Value) (b : Bool) :
    possible u v i k b ↔ (if u = 0 then k else u) = v ∧
      (b = true ∨ (if i = 0 then k else i) = v) :=
  Copy.conditional_possible_iff (spec u v) i k b (by change x ≠ y; decide)

-- The initializer selects the other arm but the shared name still writes 1.
-- The standalone nonzero guard would require an edge here.
example : possible 1 1 0 1 false := by rw [criterion]; decide

-- The literal arm cannot share a write of 2. An edge is now necessary.
example : possible 2 2 0 1 true ∧ ¬ possible 2 2 0 1 false := by
  rw [criterion, criterion]; decide

-- A zero load takes the literal arm. An edge cannot repair a wrong label.
example : possible 0 1 1 1 false ∧ ¬ possible 0 0 0 1 true := by
  rw [criterion, criterion]; decide

-- A counterexample to transferring the equality guard to the nonzero
-- statement. Even changing the derivation of this same model cannot help.
example : ∃ P, ∃ h : ConditionalCopy initThread r x y 2 1 (.eqEE (.reg r) (.val 1)) P,
    P.Complete ∧ (spec 2 1).Observes P 1 2 ∧ ¬ P.dep 1 2 ∧
    2 ∈ h.yes.events ∧ 2 ∈ h.no.events ∧ ¬ Denotes initThread (conditionalCopy r x y 2 1) P := by
  obtain ⟨P, h, full, obs, free, l, m⟩ := Copy.eq_one_coalesces (spec 2 1) 2 (by decide) rfl
  refine ⟨P, h, full, obs, free, l, m, ?_⟩
  intro den
  have bad : possible 2 1 2 1 false := ⟨P, 1, 2, den, full, obs, by simp [free]⟩
  rw [criterion] at bad
  simp at bad

-- I3–I5 are all satisfied by the complete literal write in §4.6.
-- The two Coq congruences cover different representatives of both operands.
example {A B P : Model} (a : (spec 2 1).store.Equivalent A)
    (b : (literalWrites [2] initThread y 1).Equivalent B)
    (p : (literalWrites [2] initThread y 1).Equivalent P) (e : Event) :
    Branch P A B (.eqEE (.reg r) (.val 1)) ∧
    (ifPre A B (.eqEE (.reg r) (.val 1)) e).Tautology := by
  have br := Copy.eq_one_branch (spec 2 1) rfl
  refine ⟨(if_more p a b _).mp br, fun w => (if_κ_def_more a b _ e w).mp ?_⟩
  exact (br.pre e w).mp (holds_tt w)

-- A shared name cannot carry conflicting labels, even with compatible order.
example : ¬ Branch (buildBranch (spec 1 1).store (spec 1 1).store
    (literalWrites [2] initThread y 2) .tt) (spec 1 1).store (literalWrites [2] initThread y 2) .tt := by
  intro h
  have clash := (h.labels.left 2 List.mem_cons_self).symm.trans (h.labels.right 2 List.mem_cons_self)
  simp [Copy.store, spec, Copy.writeLabel, literalWrites, ofNamed_label] at clash

-- Different selectable names can take opposite arms. Completeness then
-- requires overlap on the very same destination, regardless of list multiplicity.
example {P : Model} {d f : Event}
    (c : ConditionalCopy initThread r x y 0 1 (.neg (.eqEE (.reg r) (.val 0))) P)
    (full : P.Complete) (hd : c.Selectable d) (hf : c.Selectable f)
    (vd : c.loaded d = 0) (vf : c.loaded f = 1) :
    d ≠ f ∧ ∃! e, e ∈ c.yes.events ∧ e ∈ c.no.events := by
  obtain ⟨e, he, unique⟩ := ConditionalCopy.unique_store c (by decide) rfl full
  have need (a : Event) (ha : c.Selectable a) :=
    (ConditionalCopy.selected_necessary c (by decide) rfl (· ≠ 0)
      (by intro w; rw [holds_neg]; simp [Formula.Holds, Formula.eval, Expr.eval]) full ha he).1
  have zero := need d hd
  have one := need f hf
  simp [ConditionalCopy.Matches, vd] at zero
  simp [ConditionalCopy.Matches, vf] at one
  exact ⟨by grind, e, ⟨one.1, zero.1⟩, fun a h => unique a ((c.branch.union.events a).mpr (.inl h.1))⟩

-- Realize opposite arms with two selectable names, a repeated list
-- entry, and no edges. R3 is Qx at both names, independent of Qy.
example : ∃ P, ∃ h : ConditionalCopy initThread r x y 0 1 (.neg (.eqEE (.reg r) (.val 0))) P,
    Denotes initThread (conditionalCopy r x y 0 1) P ∧ P.Complete ∧
    h.load.events = [1, 3, 1] ∧ h.Selectable 1 ∧ h.Selectable 3 ∧
    h.loaded 1 = 1 ∧ h.loaded 3 = 0 ∧ ∀ d e, ¬ P.dep d e := by
  let v : Event → Value := fun d => if d = 1 then 1 else 0
  let g : Event → Formula := fun d => if d = 1 then .q y else (.q y : Formula).neg
  let R := readAlternatives [1, 3, 1] initThread r .relaxed x v g
  have rd : Read R initThread r .relaxed x v g := by
    apply (readAlternatives_iff _ _ _ _ _ _ _).mpr
    refine ⟨by simp [Exclusive, g, Formula.Satisfiable], ?_, ?_⟩
    · intro w; simp [g]; grind
    · intro d; unfold g; split <;> rfl
  let A := (spec 1 1).store
  let B := literalWrites [2] initThread y 1
  let test := Formula.neg (.eqEE (.reg r) (.val 0))
  let C := buildBranch B A B test
  have eq := Copy.eq_one_branch (spec 1 1) rfl
  have br : Branch C A B test := (buildBranch_iff (write_wf (Copy.write _)) eq.wf rfl).mpr
    ⟨eq.union, eq.labels⟩
  let join := fun a b => buildSeq a b (Copy.edge false) (Copy.edge_irrefl false) (Copy.edge_trans false)
  let L := join R C
  let I := literalWrites [0] initThread x 0
  let P := join I L
  have inner : Seq L R C := by
    apply (buildSeq_iff (read_wf rd) br.wf _ _ _).mpr
    have l : R.events = [1, 3, 1] := rfl
    have t : C.events = [2] := rfl
    simp [l, t, rd.dep, Copy.edge, dep_irrefl]
  have init : I.Complete := literal_complete _ _ _ _
  have outer : Seq P I L := by
    apply (buildSeq_iff init.wf inner.wf _ _ _).mpr
    have l : I.events = [0] := rfl
    have t : L.events = [1, 3, 1, 2] := rfl
    have free (d e : Event) : ¬ L.dep d e := by simp [L, join, buildSeq_dep, Copy.edge]
    simp [l, t, free, Copy.edge, dep_irrefl]
  cases literal_store 0 initThread x 0 with
  | write wi =>
    cases literal_store 2 initThread y 1 with
    | write wb =>
      let h : ConditionalCopy initThread r x y 0 1 test P :=
        ⟨I, R, A, B, C, L, _, v, _, _, g, wi, rd, Copy.write _, wb, br, inner, outer⟩
      let world (b : Bool) : World := ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => b⟩
      refine ⟨P, h, (conditionalCopy_iff _ _ _ _ _ _ _).mpr ⟨h⟩, ?_, rfl,
        ⟨List.mem_cons_self, world true, rfl⟩, ⟨by change 3 ∈ [1, 3, 1]; decide, world false, rfl⟩,
        rfl, rfl, by simp [P, join, buildSeq_dep, Copy.edge]⟩
      apply (ConditionalCopy.complete_iff h (by decide) rfl).mpr
      refine ⟨init, by change [2] ≠ []; decide, ?_, ?_⟩
      · intro d hd w
        change d ∈ [1, 3, 1] at hd
        simp only [h, R, readAlternatives, Model.ofNamed, hd, ↓reduceIte]
        simp [afterInit, World.setQ, World.setLoc, Formula.Holds, Formula.eval]
      · intro e he w d _ _ z hz
        have ev : e = 2 := List.mem_singleton.mp he
        subst e
        have casesZ : z = 0 ∨ z = 1 := by
          change v d = z ∨ _ at hz
          unfold v at hz; grind
        rw [Branch.pre_on h.branch he]
        rcases casesZ with rfl | rfl
        · right
          refine ⟨?_, List.mem_cons_self, holds_tt _⟩
          simp [test, Formula.Holds, Formula.eval, Expr.eval, World.setReg]
        · left
          refine ⟨?_, List.mem_cons_self, ?_⟩
          · simp [test, Formula.Holds, Formula.eval, Expr.eval, World.setReg]
          · change ((spec 1 1).guard).Holds _
            simp [spec, Copy.guard, Formula.Holds, Formula.eval, Expr.eval, World.setReg]

end Silmaril.Semantics.PwT
