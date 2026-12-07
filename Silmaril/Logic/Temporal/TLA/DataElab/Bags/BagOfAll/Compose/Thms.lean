module

public import Silmaril.Logic.Temporal.TLA.DataElab.Bags.BagOfAll.Compose.Defs

public section

/-! Evaluation laws for `compose`, uniform over every admitted expression.

A hole whose operand is a bag with a finite domain has the pushed-forward
graph as its value, so `Graph.count_bagOfAll` and the other `Graph.bagOfAll`
laws describe it, and `Graph.bagOfAll_reference` ties it to the pinned `Sum`
recursion. The enclosing expression is then evaluated with that value in the
hole's slot. A hole outside the guarded domain makes the whole value `none`. -/

namespace Silmaril.Logic.Temporal.TLA.DataElab.Bags.BagOfAll

open Data.Tagged

universe u

variable (policy : Tagged.Policy.{u}) (collection : Tagged.CollectionPolicy.{u})
  (invalid : BagPolicy.{u}) (valuation : Valuation Value.{u})

theorem Hole.value_of_bag {hole : Hole} {witnesses : Nat → Value.{u}} {g : Graph.{u}}
    (bag : evalExpr policy collection invalid valuation hole.bag witnesses = .function g)
    (hg : g.IsBag) (hfin : g.domain.Finite) :
    hole.value policy collection invalid valuation witnesses =
      some (.function (g.bagOfAll fun key =>
        evalExpr policy collection invalid valuation hole.map (withWitness witnesses hole.slot key))) := by
  rw [Hole.value, bag, Value.bagOfAll_function hg hfin]

theorem Hole.value_of_not_bag {hole : Hole} {witnesses : Nat → Value.{u}} {g : Graph.{u}}
    (bag : evalExpr policy collection invalid valuation hole.bag witnesses = .function g)
    (h : ¬ (g.IsBag ∧ g.domain.Finite)) :
    hole.value policy collection invalid valuation witnesses = none := by
  rw [Hole.value, bag, Value.bagOfAll_undefined h]

theorem Hole.value_of_nonfunction {hole : Hole} {witnesses : Nat → Value.{u}} {v : Value.{u}}
    (bag : evalExpr policy collection invalid valuation hole.bag witnesses = v) (h : v.asFunction = none) :
    hole.value policy collection invalid valuation witnesses = none := by
  rw [Hole.value, bag, Value.bagOfAll_nonfunction h]

theorem evalHoles_cons_of_value {hole : Hole} {rest : List Hole} {witnesses : Nat → Value.{u}}
    {value : Value.{u}} (h : hole.value policy collection invalid valuation witnesses = some value) :
    evalHoles policy collection invalid valuation witnesses (hole :: rest) =
      evalHoles policy collection invalid valuation (withWitness witnesses hole.slot value) rest := by
  simp [evalHoles, h]

theorem evalHoles_cons_of_none {hole : Hole} {rest : List Hole} {witnesses : Nat → Value.{u}}
    (h : hole.value policy collection invalid valuation witnesses = none) :
    evalHoles policy collection invalid valuation witnesses (hole :: rest) = none := by
  simp [evalHoles, h]

/-- With every hole defined, the expression is evaluated with their values. -/
theorem Composite.eval_of_evalHoles {composite : Composite} {witnesses : Nat → Value.{u}}
    (h : evalHoles policy collection invalid valuation (fun _ => .set .empty) composite.holes =
      some witnesses) :
    composite.eval policy collection invalid valuation =
      some (evalExpr policy collection invalid valuation composite.result witnesses) := by
  rw [Composite.eval, h, Option.map_some]

theorem Composite.eval_of_evalHoles_none {composite : Composite}
    (h : evalHoles policy collection invalid valuation (fun _ => .set .empty) composite.holes = none) :
    composite.eval policy collection invalid valuation = none := by
  rw [Composite.eval, h, Option.map_none]

/-- Without a `BagOfAll` call, the expression is evaluated as `Checked.lowerState` lowers it. -/
theorem Composite.eval_of_nil {composite : Composite} (h : composite.holes = []) :
    composite.eval policy collection invalid valuation =
      some (evalExpr policy collection invalid valuation composite.result fun _ => .set .empty) :=
  composite.eval_of_evalHoles policy collection invalid valuation (by rw [h]; rfl)

end Silmaril.Logic.Temporal.TLA.DataElab.Bags.BagOfAll
