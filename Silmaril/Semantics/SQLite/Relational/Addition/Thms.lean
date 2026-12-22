module

public import Silmaril.Semantics.SQLite.Relational.Addition.Defs
import Silmaril.Proofs.Semantics.SQLite.Relational.Addition.Laws

public section

namespace Silmaril.SQLite.Relational.Addition

open Substitution

/-- One addition of two INTEGER values succeeds and gives the exact mathematical sum.
The bounds on both inputs and their sum follow `BoundedSum` (Addition/Defs.lean
lines 24–29). They exclude the switch to floating point on overflow described
in SQLite 3.54.1 `lang_expr.html` lines 2564–2567. -/
theorem sqlArith_add_exact (a b : Int64)
    (aLo : 0 ≤ a.toInt) (aHi : a.toInt ≤ 9223372036854775807)
    (bLo : 0 ≤ b.toInt) (bHi : b.toInt ≤ 9223372036854775807)
    (lo : 0 ≤ a.toInt + b.toInt) (hi : a.toInt + b.toInt ≤ 9223372036854775807) :
    ∃ n : Int64, n.toInt = a.toInt + b.toInt ∧
      sqlArith .add (.integer a) (.integer b) = .ok (.integer n) :=
  Proofs.sqlArith_add_exact_proof a b aLo aHi bLo bHi lo hi

/-- Every bounded addition tree evaluates to the same INTEGER in every row.
Reading that INTEGER back gives the tree's exact mathematical value
(`Task.evalExact`, Addition/Defs.lean lines 39–43). -/
theorem eval_exact (e : ClosedExpr) (z : Int) (h : BoundedSum e z) :
    ∃ n : Int64, n.toInt = z ∧ ∀ row : RowEnv, ClosedExpr.eval row e = .ok (.integer n) :=
  Proofs.eval_exact_proof e z h

/-- For a bounded addition tree after parsing, `selectOne` succeeds with exactly
one row containing one INTEGER equal to the exact mathematical sum
(`Task.selectExact`, Addition/Defs.lean lines 21–37 and 45–49). -/
theorem select_exact :
  ∀ (e : ClosedExpr) (z : Int), BoundedSum e z →
    ∃ n : Int64, n.toInt = z ∧ selectOne e = .ok [[.integer n]] :=
  Proofs.select_exact_proof

end Silmaril.SQLite.Relational.Addition
