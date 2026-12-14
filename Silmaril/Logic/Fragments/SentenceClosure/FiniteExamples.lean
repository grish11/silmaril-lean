module

import Silmaril.Logic.Fragments.SentenceClosure.NormalForm

/-! Regression checks for empty clauses, collisions, order and distribution. -/

namespace Silmaril.Logic.Fragments

universe u
variable {A : Type u}

example (V : A → Prop) : CNF.eval V [] ∧ ¬ CNF.eval V [[]] :=
  ⟨CNF.eval_nil V, CNF.empty_clause V [[]] (by simp)⟩

example (V : A → Prop) : ¬ DNF.eval V [] ∧ DNF.eval V [[]] :=
  ⟨DNF.eval_nil V, DNF.empty_term V [[]] (by simp)⟩

example : ([1, 2, 1] : List Nat) ≠ [2, 1] ∧
    ([1, 2, 1] : List Nat).toFinset = [2, 1].toFinset := by decide

example : [true, false].map (fun _ => ()) = [(), ()] ∧
    ({true, false} : Finset Bool).image (fun _ => ()) = {()} := by decide

example (a b : A) :
    (Positive.disj (.conj (.atom a) (.atom b)) (.conj (.atom b) (.atom a))).toCNF =
      [[a, b], [a, a], [b, b], [b, a]] := rfl

example (a b : A) :
    (Positive.conj (.disj (.atom a) (.atom b)) (.disj (.atom b) (.atom a))).toDNF =
      [[a, b], [a, a], [b, b], [b, a]] := rfl

example (p : Positive A) (V : A → Prop) :
    (CNF.toPositive p.toCNF).eval V ↔ (DNF.toPositive p.toDNF).eval V := by simp

example (p : Positive A) (V : A → Prop) :
    finsetCNF.eval V (cnfFinset.translate p.toCNF) ↔ p.eval V :=
  (positiveCNF.comp cnfFinset).satisfaction V p

example (p : Positive A) (V : A → Prop) :
    finsetDNF.eval V (dnfFinset.translate p.toDNF) ↔ p.eval V :=
  (positiveDNF.comp dnfFinset).satisfaction V p

end Silmaril.Logic.Fragments
