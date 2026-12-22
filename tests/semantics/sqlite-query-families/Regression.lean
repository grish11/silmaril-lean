module

public import Silmaril.Semantics.SQLite.Relational.Addition.Thms

namespace Silmaril.SQLite.Relational.Addition

open Substitution

-- Check the two public claims and spell out the row result independently
-- (Addition/Defs.lean lines 41–49).
example : Task.evalExact := eval_exact
example : Task.selectExact := select_exact

example (e : ClosedExpr) (z : Int) (h : BoundedSum e z) :
    ∃ n : Int64, n.toInt = z ∧ selectOne e = .ok [[.integer n]] :=
  select_exact e z h

-- Check both endpoints directly (Addition/Defs.lean lines 24–37,
-- SQLite 3.54.1 lang_expr.html lines 2564–2567 and lang_select.html
-- lines 11101–11103 and 11276–11286).
example : BoundedSum (.litValue (.integer 0)) 0 := .lit 0 (by decide) (by decide)
example : selectOne (.litValue (.integer 0)) = .ok [[.integer 0]] := rfl

private def atMax : ClosedExpr :=
  .arith .add
    (.arith .add (.litValue (.integer 1)) (.litValue (.integer 2)))
    (.arith .add (.litValue (.integer 9223372036854775800)) (.litValue (.integer 4)))

example : BoundedSum atMax 9223372036854775807 := by
  refine .add (.add (.lit 1 ?_ ?_) (.lit 2 ?_ ?_) ?_ ?_)
    (.add (.lit 9223372036854775800 ?_ ?_) (.lit 4 ?_ ?_) ?_ ?_) ?_ ?_
  all_goals decide

example : selectOne atMax = .ok [[.integer 9223372036854775807]] := rfl

-- Pin the axiom lists (AGENTS.md lines 76–81, Lean/Elab/Print.lean lines
-- 293–303 and Init/Notation.lean lines 865–876 and 919–923).
/--
info: 'Silmaril.SQLite.Relational.Addition.sqlArith_add_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sqlArith_add_exact

/--
info: 'Silmaril.SQLite.Relational.Addition.eval_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms eval_exact

/--
info: 'Silmaril.SQLite.Relational.Addition.select_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms select_exact

-- A03 (addition.sql lines 9–11 and addition.expected line 3).
example :
    selectOne (.arith .add (.litValue (.integer 12))
      (.arith .add (.litValue (.integer 3)) (.litValue (.integer 4)))) =
      .ok [[.integer 19]] := rfl

end Silmaril.SQLite.Relational.Addition
