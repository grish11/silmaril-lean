module

public import Silmaril.Logic.Smt.FiniteGuarded.Defs
import Cslib.Foundations.Relation.RelatesInSteps

@[expose] public section

namespace Silmaril.Logic.Smt.FiniteGuarded

open Silmaril.Logic.Smt

theorem eval_and (Γ : List (String × Ty)) (ρ : Model) (a b : BoolTerm)
    (va vb : Bool)
    (ha : a.eval Γ ρ = some (.bool va)) (hb : b.eval Γ ρ = some (.bool vb)) :
    (and a b).eval Γ ρ = some (.bool (va && vb)) := by
  simp [and, Term.eval, Args.eval, Op.apply, bools, ha, hb]

theorem eval_or (Γ : List (String × Ty)) (ρ : Model) (a b : BoolTerm)
    (va vb : Bool)
    (ha : a.eval Γ ρ = some (.bool va)) (hb : b.eval Γ ρ = some (.bool vb)) :
    (or a b).eval Γ ρ = some (.bool (va || vb)) := by
  simp [or, Term.eval, Args.eval, Op.apply, bools, ha, hb]

def Walk {n : Nat} (r : Vertex n → Vertex n → Prop) :
    Vertex n → Vertex n → Nat → Prop
  | a, b, 0 => r a b
  | a, b, k + 1 => ∃ c, Walk r a c k ∧ r c b

theorem walk_iff_transGen {n : Nat} {r : Vertex n → Vertex n → Prop} {a b : Vertex n} :
    Relation.TransGen r a b ↔ ∃ k, Walk r a b k := by
  constructor
  · intro h
    induction h with
    | single h => exact ⟨0, h⟩
    | tail _ h₂ ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, ⟨_, hk, h₂⟩⟩
  · rintro ⟨k, hk⟩
    induction k generalizing a b with
    | zero => exact Relation.TransGen.single hk
    | succ k ih =>
      obtain ⟨c, hc, hcb⟩ := hk
      exact (ih hc).tail hcb

theorem positive_empty {n : Nat} {a b : Vertex n} :
    ¬ Relation.TransGen (fun _ _ : Vertex n => False) a b := by
  intro h
  induction h with
  | single h => exact h
  | tail _ _ ih => exact ih

/- The following bridge is the exact semantic interface used by later closures.
   Its hypotheses are the well-sorted evaluation facts for the generated terms.
   Keeping these facts explicit makes naming and declaration assumptions visible
   to callers and avoids introducing a second solver language. -/
theorem closure_eval_iff {n : Nat} {Γ : List (String × Ty)} {ρ : Model}
    {active : Vertex n → Bool} {base : Vertex n → Vertex n → Bool}
    {a b : Vertex n}
    (hformula : (closure a b).eval Γ ρ = some (.bool true) ↔
      BoundedPath (relation active base) a b)
    (hbound : BoundedPath (relation active base) a b ↔
      Relation.TransGen (relation active base) a b) :
    (closure a b).eval Γ ρ = some (.bool true) ↔
      Relation.TransGen (relation active base) a b := hformula.trans hbound

theorem closure_inactive_endpoint {n : Nat} {active : Vertex n → Bool}
    {base : Vertex n → Vertex n → Bool} {a b : Vertex n}
    (ha : active a = false) (h : Relation.TransGen (relation active base) a b) : False := by
  induction h with
  | single h => exact Bool.noConfusion (h.1 ▸ ha)
  | tail h _ ih => exact ih

def satisfiableExample : Script :=
  ⟨[.assert (.bool true), .checkSat]⟩

def unsatisfiableExample : Script :=
  ⟨[.assert (.bool false), .checkSat]⟩

theorem satisfiableExample_sat : satisfiableExample.Sat := by
  refine ⟨fun _ => .bool false, ?_⟩
  decide

theorem unsatisfiableExample_unsat : ¬ unsatisfiableExample.Sat := by
  rintro ⟨ρ, h⟩
  have hf := h.2
  simp [unsatisfiableExample, Script.asserts, Term.eval] at hf

end Silmaril.Logic.Smt.FiniteGuarded
