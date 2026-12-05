module

public import Silmaril.Logic.Smt.FiniteGuarded.Defs

@[expose] public section
namespace Silmaril.Logic.Smt.FiniteGuarded
open Silmaril.Logic.Smt

theorem eval_and (Γ : List (String × Ty)) (ρ : Model) (a b : BoolTerm)
    (va vb : Bool) (ha : a.eval Γ ρ = some (.bool va))
    (hb : b.eval Γ ρ = some (.bool vb)) :
    (and a b).eval Γ ρ = some (.bool (va && vb)) := by
  simp [and, Term.eval, Args.eval, Op.apply, bools, ha, hb]

theorem eval_or (Γ : List (String × Ty)) (ρ : Model) (a b : BoolTerm)
    (va vb : Bool) (ha : a.eval Γ ρ = some (.bool va))
    (hb : b.eval Γ ρ = some (.bool vb)) :
    (or a b).eval Γ ρ = some (.bool (va || vb)) := by
  simp [or, Term.eval, Args.eval, Op.apply, bools, ha, hb]

theorem eval_var_bool {Γ : List (String × Ty)} {ρ : Model} {x : String} {b : Bool}
    (hx : x ∈ Γ.map Prod.fst) (hv : ρ x = .bool b) :
    (Term.var x).eval Γ ρ = some (.bool b) := by
  rcases List.mem_map.mp hx with ⟨⟨name, σ⟩, hσ, hname⟩
  have hex : ∃ σ, (x, σ) ∈ Γ := by
    exact ⟨σ, hname ▸ hσ⟩
  simp [Term.eval, hex, hv]

theorem eval_maskedEdge {n : Nat} {Γ : List (String × Ty)} {ρ : Model}
    {active : Vertex n → Bool} {base : Vertex n → Vertex n → Bool}
    (ha : ∀ i : Vertex n, activeName i ∈ Γ.map Prod.fst)
    (he : ∀ i j : Vertex n, edgeName i j ∈ Γ.map Prod.fst)
    (hactive : ∀ i, ρ (activeName i) = .bool (active i))
    (hedge : ∀ i j, ρ (edgeName i j) = .bool (base i j)) (a b : Vertex n) :
    (maskedEdge a b).eval Γ ρ = some (.bool (active a && active b && base a b)) := by
  have hb := eval_and Γ ρ (activeTerm b) (edgeTerm a b) (active b) (base a b)
    (eval_var_bool (ha b) (hactive b)) (eval_var_bool (he a b) (hedge a b))
  calc
    (maskedEdge a b).eval Γ ρ = some (.bool (active a && (active b && base a b))) :=
      eval_and Γ ρ (activeTerm a) (and (activeTerm b) (edgeTerm a b))
        (active a) (active b && base a b) (eval_var_bool (ha a) (hactive a)) hb
    _ = some (.bool (active a && active b && base a b)) := by rw [Bool.and_assoc]

theorem eval_through {n : Nat} {Γ : List (String × Ty)} {ρ : Model}
    (r : TermMatrix n) (values : BoolMatrix n)
    (hr : ∀ a b, (r a b).eval Γ ρ = some (.bool (values a b))) (k : Vertex n) :
    ∀ a b, (throughTerms r k a b).eval Γ ρ =
      some (.bool (boolThrough values k a b)) := by
  intro a b
  exact eval_or Γ ρ (r a b) (and (r a k) (r k b)) (values a b)
    (values a k && values k b) (hr a b)
    (eval_and Γ ρ (r a k) (r k b) (values a k) (values k b)
      (hr a k) (hr k b))

theorem eval_stages {n : Nat} {Γ : List (String × Ty)} {ρ : Model}
    (ks : List (Vertex n)) (r : TermMatrix n) (values : BoolMatrix n)
    (hr : ∀ a b, (r a b).eval Γ ρ = some (.bool (values a b))) :
    ∀ a b, (stages ks r a b).eval Γ ρ = some (.bool (boolStages ks values a b)) := by
  induction ks generalizing r values with
  | nil => exact hr
  | cons k ks ih =>
      apply ih (r := throughTerms r k) (values := boolThrough values k)
      exact eval_through r values hr k

theorem eval_warshall {n : Nat} {Γ : List (String × Ty)} {ρ : Model}
    (values : BoolMatrix n)
    (hbase : ∀ a b, (baseTerms a b).eval Γ ρ = some (.bool (values a b))) :
    ∀ a b, (closure a b).eval Γ ρ = some (.bool (boolWarshall values a b)) := by
  exact eval_stages (List.finRange n) baseTerms values hbase

 theorem satisfiableExample : Script.Sat
    ⟨[Cmd.assert (.bool true), Cmd.checkSat]⟩ := by
  refine ⟨fun _ => .bool false, ?_⟩
  decide

theorem unsatisfiableExample : ¬ Script.Sat
    ⟨[Cmd.assert (.bool false), Cmd.checkSat]⟩ := by
  rintro ⟨ρ, h⟩
  have hf := h.2
  simp [Script.asserts, Term.eval] at hf

def guardedChainSat : Script :=
  ⟨[Cmd.declare "a0" .bool, Cmd.declare "a1" .bool, Cmd.declare "a2" .bool,
    Cmd.declare "e01" .bool, Cmd.declare "e12" .bool,
    Cmd.assert (and (and (.var "a0") (and (.var "a1") (.var "e01")))
      (and (.var "a1") (and (.var "a2") (.var "e12")))), Cmd.checkSat]⟩

def guardedChainSwitchUnsat : Script :=
  ⟨[Cmd.declare "a0" .bool, Cmd.declare "a1" .bool, Cmd.declare "a2" .bool,
    Cmd.declare "e01" .bool, Cmd.declare "e12" .bool,
    Cmd.assert (.app .not (.cons (.bool true) .nil)),
    Cmd.assert (and (and (.var "a0") (and (.var "a1") (.var "e01")))
      (and (.var "a1") (and (.var "a2") (.var "e12")))), Cmd.checkSat]⟩

theorem guardedChainSat_sat : guardedChainSat.Sat := by
  refine ⟨fun _ => .bool true, ?_⟩
  decide

theorem guardedChainSwitchUnsat_unsat : ¬ guardedChainSwitchUnsat.Sat := by
  rintro ⟨ρ, h⟩
  have hf := h.2
  simp [guardedChainSwitchUnsat, Script.asserts, and, Term.eval, Args.eval, Op.apply] at hf

end Silmaril.Logic.Smt.FiniteGuarded
