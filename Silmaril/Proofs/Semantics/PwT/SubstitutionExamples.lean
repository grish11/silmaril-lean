module

import Silmaril.Semantics.PwT.Denotation.Thms

/-! Checks of syntactic support, functional bindings and the Coq R4 quantifiers. -/

namespace Silmaril.Semantics.PwT

private def r : Reg := ⟨1, by decide⟩
private def x : Loc := ⟨2, by decide⟩

-- A register replacement can introduce a new event name.
example (p : Formula) (h : r ∈ p.usedRegs) :
    8 ∈ (p.substReg r (.ereg 8)).usedERegs :=
  (Formula.used_eregs_subst_reg _ _ _ _).mpr (.inr ⟨h, List.mem_cons_self⟩)

-- Freshness of the replacement is essential to commutation.
example : ((Formula.eqEE (.reg r) (.val 0)).substReg r (.ereg 8)).substERegValList [(8, 5)] ≠
    ((Formula.eqEE (.reg r) (.val 0)).substERegValList [(8, 5)]).substReg r (.ereg 8) := by
  decide

-- Conflicting values for the same key make order observable.
example : (Expr.ereg 8).substERegValList [(8, 4), (8, 5)] = .val 5 ∧
    (Expr.ereg 8).substERegValList [(8, 5), (8, 4)] = .val 4 := by decide

-- Reorder and repeat load labels without changing the syntax of a postcondition.
example (p : Formula) (lbl : Event → Action) :
    p.substERegValList (loadValues [0, 1, 0] lbl) =
      p.substERegValList (loadValues [1, 0] lbl) := by
  apply Formula.subst_ereg_val_list_eqv_func_lists p (fun hu hv => theta_func_list _ _ hu hv)
  rintro ⟨e, v⟩
  simp [mem_loadValues, or_comm]

-- Binding removes the read name even from the original postcondition.
example (p : Formula) (P : Model) (hit : (8, 5) ∈ P.theta) :
    (p.substReg r (.ereg 8)).substERegValList P.theta = (p.substERegValList P.theta).substReg r (.val 5) ∧
      8 ∉ (p.substERegValList P.theta).usedERegs := by
  refine ⟨Formula.compose_subst_ereg_val_list_subst_reg p r (fun hu hv => theta_functional P hu hv) hit, ?_⟩
  exact fun h => ((Formula.mem_bound _ _ _).mp h).2 (List.mem_map_of_mem hit)

example (g : Event → Formula) (v : Event → Value) (D : EventSet) [DecidablePred D] (p : Formula) :
    (readPT [0, 1, 0] r x v g D r p).Equiv (readPT [1, 0] r x v g D r p) :=
  read_τ_def_more (by simp [or_comm]) _ _ _ _ _ _ _

-- Even a nonempty list cannot implement universal fallback with all guards false.
example (es : List Event) (S : Transformer) :
    ¬ ∀ s p, (S p).Equiv (readPT es r x id (fun _ => .ff) (fun _ => True) s p) := by
  intro h
  have cover := readPT_cover _ _ _ _ _ _ _ h
  let w : World := ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => true⟩
  obtain ⟨a, ha, hg⟩ := (holds_disjList _ _).mp (cover w)
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
  exact holds_ff w hg

private def guard (e : Event) : Formula := if e = 0 then .q x else (Formula.q x).neg

-- Two alternatives, with a repeated name. The postcondition mentions the
-- second event register, so the label substitution must act on it as well.
example (D : EventSet) [DecidablePred D] (w : World) :
    ((readPT [0, 1, 0] r x id guard D r (.eqEE (.reg r) (.ereg 1))).substERegValList
      [(0, 0), (1, 1)]).Holds w ↔ w.q x = false := by
  have fn : Functional [(0, 0), (1, 1)] := by simp [Functional]; grind
  rw [holds_bound_readPT _ _ _ _ _ _ fn (by simp) (by simp [guard, Formula.usedERegs, Formula.usedExprs])]
  cases h : w.q x <;> simp [guard, h, Formula.Holds, Formula.eval, Expr.eval, Formula.substERegValList,
    World.setEReg, World.setReg]

-- For an actual READ, arbitrary indices agree after θ.
example {P : Model} {α : ThreadId} {μ : Mode} {v : Event → Value} {g : Event → Formula}
    (rd : Read P α r μ x v g) (C D : EventSet) (p : Formula) :
    ((P.transform C p).substERegValList P.theta).Equiv ((P.transform D p).substERegValList P.theta) :=
  fun w => (read_bound rd C p w).trans (read_bound rd D p w).symm

end Silmaril.Semantics.PwT
