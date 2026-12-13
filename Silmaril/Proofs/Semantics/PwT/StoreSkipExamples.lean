module

import Silmaril.Semantics.PwT.StoreSkip.Thms

/-! The two branches of §4.6 with a relaxed initializer. -/

namespace Silmaril.Semantics.PwT

private def x : Loc := ⟨1, by decide⟩
private def y : Loc := ⟨2, by decide⟩
private def r : Reg := ⟨3, by decide⟩

private def spec (u : Value) : Copy := ⟨initThread, r, x, y, u, 1⟩

private def possible (u i : Value) (edge : Option Bool) : Prop :=
  ∃ P d, Denotes initThread (storeSkip r x y i 1) P ∧ P.Complete ∧ (spec u).StoreOutcome P d edge

private theorem criterion (u i : Value) (edge : Option Bool) :
    possible u i edge ↔ (u ≠ 0 ↔ edge.isSome) ∧ (edge = some false → i ≠ 0) :=
  Copy.storeSkip_possible_iff (spec u) i edge (by change x ≠ y; decide)

-- Presence requires the edge when only the loaded value passes the guard.
example : possible 1 0 (some true) ∧ ¬ possible 1 0 (some false) ∧ ¬ possible 1 0 none := by
  simp [criterion]

-- With both values nonzero, either order works, even for different values.
example : possible 9 2 (some false) ∧ possible 9 2 (some true) := by simp [criterion]

-- Absence needs no condition on the initializer. No edge can force a store.
example (i : Value) : possible 0 i none ∧ ∀ b, ¬ possible 0 i (some b) := by simp [criterion]

private def eqOne (u i : Value) (edge : Option Bool) : Prop :=
  ∃ P d, Nonempty (StoreSkip initThread r x y i 1 (.eqEE (.reg r) (.val 1)) P) ∧
    P.Complete ∧ (spec u).StoreOutcome P d edge

private theorem eqCriterion (u i : Value) (edge : Option Bool) :
    eqOne u i edge ↔ (u = 1 ↔ edge.isSome) ∧ (edge = some false → i = 1) :=
  Copy.storeSkip_eq_one_iff (spec u) i edge (by change x ≠ y; decide)

-- The formula guard of the draft example, still using Coq READ/SEQ.
example : eqOne 1 0 (some true) ∧ ¬ eqOne 1 0 (some false) ∧ eqOne 1 1 (some false) := by
  simp [eqCriterion]

-- Different tests change even the existence of an absent write.
example : eqOne 2 1 none ∧ ¬ possible 2 1 none ∧ possible 2 1 (some false) ∧
    ¬ eqOne 2 1 (some false) := by
  simp [eqCriterion, criterion]

-- Both selectable alternatives constrain the same result. No ordering
-- repairs this conflict. The analogous write/write example is complete.
example {P : Model} {d f : Event}
    (h : StoreSkip initThread r x y 0 1 (.neg (.eqEE (.reg r) (.val 0))) P)
    (hd : h.Selectable d) (hf : h.Selectable f) (vd : h.loaded d = 0) (vf : h.loaded f = 1) :
    ¬ P.Complete := by
  intro full
  have need (a : Event) (ha : h.Selectable a) :=
    (StoreSkip.selected h (by decide) rfl (· ≠ 0)
      (by intro w; rw [holds_neg]; simp [Formula.Holds, Formula.eval, Expr.eval]) full ha).1
  have zero := need d hd
  have one := need f hf
  simp [vd] at zero
  simp [vf, zero] at one

-- Coq write_sat fixes the value and W1 permits at most one destination name.
example {P : Model} {e f : Event} {v : Value}
    (den : Denotes initThread (storeSkip r x y 0 1) P) (full : P.Complete)
    (he : e ∈ P.events) (hf : f ∈ P.events)
    (le : P.label e = ⟨.store .plain .relaxed y v, initThread⟩)
    (lf : P.label f = ⟨.store .plain .relaxed y 1, initThread⟩) : e = f ∧ v = 1 := by
  obtain ⟨h⟩ := (storeSkip_iff _ _ _ _ _ _ _).mp den
  obtain ⟨mem, eq⟩ := (StoreSkip.destination h (by decide) e v).mp ⟨he, le⟩
  exact ⟨StoreSkip.atMostOne h (by decide) rfl full e mem f
    ((StoreSkip.destination h (by decide) f 1).mp ⟨hf, lf⟩).1, eq⟩

-- Even an empty literal WRITE clears Qy when taken. The skip arm
-- preserves it. The result and both operands may change representatives.
example {T A B : Model} {g : Formula} (fresh : g.usedERegs = [])
    (a : (optionalLiteral 2 initThread y 1 false).Equivalent A) (b : Model.init.Equivalent B)
    (t : (buildBranch (optionalLiteral 2 initThread y 1 false)
      (optionalLiteral 2 initThread y 1 false) Model.init g).Equivalent T)
    (w : World) (D : EventSet) :
    (T.termination.Holds w ↔ ¬ g.Holds w) ∧
    ((T.transform D (.q y)).Holds w ↔ ¬ g.Holds w ∧ w.q y) := by
  have wr := optionalLiteral_write 2 initThread y 1 false
  have seq := seq_init_right (write_wf wr)
  have br := (if_more t a b g).mp ((buildBranch_iff (write_wf wr) (skip_wf skip_init) fresh).mpr
    ⟨seq.union, seq.labels⟩)
  have sk := (skip_more b).mp skip_init
  have wa := (write_more a _ _ _ _ _).mp wr
  have empty : A.events = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he; exact List.not_mem_nil ((a.events e).mpr he)
  rw [(Branch.skip_right br sk).2.2 w, wa.termination w, Branch.transform_skip br sk D _ w,
    holds_disj, holds_conj, holds_conj, holds_neg, wa.transform D _ w]
  simp [Model.enabled, empty, Formula.disjList, Formula.Holds, Formula.eval, writePT, World.setQ, World.setLoc]

example {P Q : Model} (h : P.Equivalent Q) (v : Event → Value) (e : Event) :
    (writePre P (.val 1) v e).Equiv (writePre Q (.val 1) v e) :=
  write_κ_def_more h _ _ _

end Silmaril.Semantics.PwT
