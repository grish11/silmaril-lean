module

import Silmaril.Semantics.PwT.DraftRead.Thms
import Silmaril.Semantics.PwT.SelectedCopy.Thms

/-! The quantified fallback, domain restriction and acquiring termination. -/

namespace Silmaril.Semantics.PwT

private def x : Loc := ⟨1, by decide⟩
private def r : Reg := ⟨2, by decide⟩
private def p : Formula := .eqEE (.reg r) (.val 0)
private def world (v : Value) (q : Bool) : World :=
  ⟨fun _ => 0, fun _ => v, fun _ => 0, fun _ => q⟩

private def rule (es : List Event) (g : Formula) : DraftRead where
  values := [0, 1]
  zero := by decide
  one := by decide
  events := es
  r := r
  x := x
  mode := .relaxed
  readMode := .inl rfl
  value := fun _ => 1
  inRange := by simp
  guard := fun _ => g

private def empty := rule [] .tt

-- Fig. 1 would leave p unchanged. Def. 9.1 R4c and the empty
-- case of Def. 9.4 demand that p hold for both possible values.
example (D : EventSet) :
    p.Holds (world 0 false) ∧ empty.termination.Holds (world 0 false) ∧
    ¬ (empty.transform D p).Holds (world 0 false) := by
  rw [DraftRead.inactive empty D p _ (by simp [DraftRead.Active, empty, rule]),
    DraftRead.holds_fallback, DraftRead.holds_termination]
  simp [empty, rule, p, world, Formula.Holds, Formula.eval, Expr.eval, World.setReg]

-- Failure of X2 also occurs on nonempty support, with a fresh,
-- exclusive guard. It persists for any dependency index.
example (D : EventSet) : let a := rule [5] (.q x)
    let w := world 0 false
    a.InDomain w ∧ (a.transform D (p.disj p.neg)).Holds w ∧
    ¬ (a.transform D p).Holds w ∧ ¬ (a.transform D p.neg).Holds w := by
  let a := rule [5] (.q x)
  let w := world 0 false
  have off : ¬ a.Active w := by simp [a, rule, w, world, DraftRead.Active, Formula.Holds, Formula.eval]
  change a.InDomain w ∧ (a.transform D _).Holds w ∧ ¬ (a.transform D p).Holds w ∧
    ¬ (a.transform D _).Holds w
  simp only [DraftRead.inactive a D _ w off, DraftRead.holds_fallback, holds_disj, holds_neg]
  simp [a, rule, w, world, p, DraftRead.InDomain, Formula.Holds, Formula.eval, Expr.eval, World.setReg]

-- No lawful family can represent the empty rule even only on in-domain worlds.
example : ¬ ∃ T : Family, IsFamily (· ∈ empty.events) T ∧
    ∀ D q w, empty.InDomain w → ((T D q).Holds w ↔ (empty.transform D q).Holds w) := by
  rw [DraftRead.finite_extension_iff empty (by simp [Exclusive, empty, rule])]
  intro covered
  have bad := covered (world 0 false) (by simp [DraftRead.InDomain, empty, rule, world])
  simp [DraftRead.Active, empty, rule] at bad

-- R4 with an active guard, value 1, local value 0 and event register 0.
-- Adding the dependency excludes 0 and makes the implication vacuous.
example : let a := rule [5] .tt
    ¬ (a.formula (fun _ => False) p.neg).Holds (world 0 true) ∧
    (a.formula (fun _ => True) p.neg).Holds (world 0 true) := by
  unfold Formula.Holds
  decide

-- On a two-value domain the guard covers every valuation. It fails
-- at ordinary register value 2 in the existing natural-valued logic.
private def boundedRule := rule [5] (p.disj (.eqEE (.reg r) (.val 1)))

example : ¬ IsFamily (· ∈ boundedRule.events) boundedRule.transform ∧
    ∃ T : Family, IsFamily (· ∈ boundedRule.events) T ∧
      ∀ D q w, boundedRule.InDomain w → ((T D q).Holds w ↔ (boundedRule.transform D q).Holds w) := by
  have ex : Exclusive boundedRule.events boundedRule.guard := by simp [Exclusive, boundedRule, rule]
  have active (w : World) : boundedRule.Active w ↔ w.reg r = 0 ∨ w.reg r = 1 := by
    simp [DraftRead.Active, boundedRule, rule, p, Formula.Holds, Formula.eval, Expr.eval]
  rw [DraftRead.isFamily_iff boundedRule ex, DraftRead.finite_extension_iff boundedRule ex]
  constructor
  · intro all
    have bad := (active _).mp (all (world 2 false))
    simp [world] at bad
  · intro w dom
    apply (active w).mpr
    simpa [boundedRule, rule] using dom.2.1 r

-- An actual Coq READ, with the same name listed twice. R4 agrees
-- on every postcondition. R5 differs already on finite-domain worlds.
private def acq := { rule [5] .tt with mode := .acquire, readMode := .inr (.inl rfl) }

private noncomputable def coq : Model :=
  readAlternatives [5, 5] initThread r .acquire x acq.value acq.guard

private theorem rd : Read coq initThread acq.r acq.mode acq.x acq.value acq.guard := by
  apply (readAlternatives_iff _ _ _ _ _ _ _).mpr
  simp [acq, rule, Exclusive, Formula.Tautology, Formula.tt, Formula.usedERegs, Formula.usedExprs]

example (D : EventSet) (q : Formula) : (coq.transform D q).Equiv (acq.transform D q) ∧
    coq.termination.Holds (world 0 false) ∧ ¬ acq.termination.Holds (world 0 false) := by
  refine ⟨DraftRead.coq_transform acq rd ?_ D q, read_terminates rd _, ?_⟩
  · intro e; change e ∈ [5, 5] ↔ e ∈ [5]; simp
  · simp [DraftRead.holds_termination, acq, world]

example : ¬ ∀ w, acq.InDomain w → (coq.termination.Holds w ↔ acq.termination.Holds w) := by
  rw [DraftRead.coq_termination_iff acq rd]; decide

-- SC needs an enabled read. R3 includes the guard and M3a is false outside.
example : let a := { rule [5] p with mode := .sc, readMode := .inr (.inr rfl) }
    a.termination.Holds (world 0 true) ∧ ¬ a.termination.Holds (world 1 true) ∧
    ¬ (a.pre 6).Holds (world 0 true) := by
  unfold Formula.Holds
  decide

-- A covered relaxed read gives a lawful family and agrees with any fallback.
example (D : EventSet) [DecidablePred D] (s : Reg) : let a := rule [5] .tt
    IsFamily (· ∈ a.events) a.transform ∧ ∀ q,
      (a.transform D q).Equiv (readPT a.events a.r a.x a.value a.guard D s q) := by
  let a := rule [5] .tt
  have cover : ∀ w, a.Active w := by simp [a, rule, DraftRead.Active]
  exact ⟨(DraftRead.isFamily_iff a (by simp [a, rule, Exclusive])).mpr cover,
    fun q w => (DraftRead.agrees_readPT_iff a D s w).mpr (cover w) q⟩

-- Substituting a fresh register and binding it preserves other free names.
example (a : DraftRead) (w : World) (s : Reg) (fresh : s ≠ r) :
    (a.fallback p).Holds w ↔ ∀ z ∈ a.values, (p.substReg a.r (.reg s)).Holds (w.setReg s z) :=
  DraftRead.fallback_fresh a p w s (by simp [p, Formula.usedRegs, Formula.usedExprs, Expr.usedRegs, fresh])

-- Complementary guards cover all worlds. Coq allows the precondition
-- Qx at both names. Draft R3 disables the second at r = 0, Qx true.
private def splitRead := { rule [5, 6] p with guard := fun e => if e = 5 then p else p.neg }

example : let a := splitRead
    let P := readAlternatives a.events initThread a.r a.mode a.x a.value a.guard
    Read P initThread a.r a.mode a.x a.value a.guard ∧
    (∀ D q, (P.transform D q).Equiv (a.transform D q)) ∧
    P.termination.Equiv a.termination ∧ ¬ (P.pre 6).Equiv (a.pre 6) := by
  let a := splitRead
  let P := readAlternatives a.events initThread a.r a.mode a.x a.value a.guard
  have h : Read P initThread a.r a.mode a.x a.value a.guard := by
    apply (readAlternatives_iff _ _ _ _ _ _ _).mpr
    refine ⟨?_, ?_, ?_⟩
    · simp [Exclusive, a, splitRead, rule, Formula.Satisfiable]
    · intro w; simp [a, splitRead, rule]; grind
    · intro e; change (if e = 5 then p else p.neg).usedERegs = []; split <;> rfl
  refine ⟨h, DraftRead.coq_transform a h (fun _ => Iff.rfl), fun _ => Iff.rfl, ?_⟩
  intro same
  have bad := (same (world 0 true)).mp rfl
  change (p.neg.conj (.q x)).Holds (world 0 true) at bad
  rw [holds_conj, holds_neg] at bad
  exact bad.1 rfl

end Silmaril.Semantics.PwT
