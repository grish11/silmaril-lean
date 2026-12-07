module

/-! # Closed exact bytes expressions

Octets are not Unicode code points. This fragment has no name reads or
method dispatch, and compares exact values unsigned and lexicographically.
-/

@[expose] public section
namespace Silmaril.Languages.Python.Core.Bytes

inductive Expr where
  | literal (contents : List UInt8)
  | concat (left right : Expr)
  deriving Repr

def Expr.eval : Expr → List UInt8
  | .literal contents => contents
  | .concat left right => left.eval ++ right.eval

inductive Comparison where
  | eq | ne | lt | le | gt | ge
  deriving Repr

def compareOctets : List UInt8 → List UInt8 → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    match compare x.toNat y.toNat with
    | .eq => compareOctets xs ys
    | other => other

def Comparison.test (op : Comparison) (left right : List UInt8) : Bool :=
  let order := compareOctets left right
  match op with
  | .eq => order == .eq
  | .ne => order != .eq
  | .lt => order == .lt
  | .le => order != .gt
  | .gt => order == .gt
  | .ge => order != .lt

/-- Stop on the first false link. The right value of a successful link
becomes the left value of its successor without evaluating it again. -/
def chain (left : List UInt8) : List (Comparison × Expr) → Bool
  | [] => true
  | (op, right) :: rest =>
    let value := right.eval
    op.test left value && chain value rest

inductive Test where
  | compare (first : Expr) (op : Comparison) (second : Expr) (rest : List (Comparison × Expr))
  | not (test : Test)
  deriving Repr

def Test.eval : Test → Bool
  | .compare first op second rest => chain first.eval ((op, second) :: rest)
  | .not test => !test.eval

end Silmaril.Languages.Python.Core.Bytes
