module

public import Silmaril.Semantics.SQLite.Relational.Substitution.Defs

/-!
# Bounded integer addition after parsing

The inputs are trees of values. SQL text and literal spellings are outside these
claims (`Substitution/Defs.lean` lines 25–29 and 83–98). SQLite 3.54.1 uses
floating point on integer overflow (`lang_expr.html` lines 2564–2567).
The existing evaluator uses `Int64` addition (`Substitution/Defs.lean` lines
322–327). The bounds below exclude overflow at every step.
-/

@[expose] public section

namespace Silmaril.SQLite.Relational.Addition

open Substitution

/-- `BoundedSum e z` describes both the allowed tree and its mathematical value.
Each rule checks the inclusive bounds in `Int` (see `Int64.toInt` and
`Int64.maxValue` in `Init/Data/SInt/Basic.lean` lines 1274–1280 and 1356–1357). -/
inductive BoundedSum : ClosedExpr → Int → Prop where
  | lit (n : Int64) (lo : 0 ≤ n.toInt) (hi : n.toInt ≤ 9223372036854775807) :
      BoundedSum (.litValue (.integer n)) n.toInt
  | add {l r : ClosedExpr} {x y : Int} (left : BoundedSum l x) (right : BoundedSum r y)
      (lo : 0 ≤ x + y) (hi : x + y ≤ 9223372036854775807) :
      BoundedSum (.arith .add l r) (x + y)

/-- New row result for a single scalar SELECT without FROM. Evaluate on the one
empty input row (SQLite 3.54.1 `lang_select.html` lines 11101–11103 and 11276–11286,
`Substitution/Defs.lean` lines 248–251 and 379–381). Preserve any error via
`Except.bind` (`Init/Control/Except.lean` lines 66–69 and 121–123). -/
def selectOne (e : ClosedExpr) : Except EvalError (List (List SqlValue)) := do
  let v ← ClosedExpr.eval (fun _ => none) e
  return [[v]]

/-- Open claim. The existing expression evaluator returns the same exact INTEGER
in every row environment (`Substitution/Defs.lean` lines 345–350 and 373–381). -/
def Task.evalExact : Prop :=
  ∀ (e : ClosedExpr) (z : Int), BoundedSum e z →
    ∃ n : Int64, n.toInt = z ∧ ∀ row : RowEnv, ClosedExpr.eval row e = .ok (.integer n)

/-- Open claim. The new `selectOne` returns exactly one row with one INTEGER
cell whose mathematical value is the exact sum. -/
def Task.selectExact : Prop :=
  ∀ (e : ClosedExpr) (z : Int), BoundedSum e z →
    ∃ n : Int64, n.toInt = z ∧ selectOne e = .ok [[.integer n]]

end Silmaril.SQLite.Relational.Addition
