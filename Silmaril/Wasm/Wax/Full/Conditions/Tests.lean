module

public import Silmaril.Wasm.Wax.Full.Conditions.Bounded
meta import Silmaril.Wasm.Wax.Full.Conditions.Bounded

/-! Regression tests for the exact bounded configuration search. -/

namespace Silmaril.Wasm.Wax.Full.Conditions.Tests

private def v (name : String) : Cond := .var (.noLoc name)
private def boolVars (n : Nat) : Vars :=
  (List.range n).map fun i => (s!"a{i}", { kind := .bool })
private def boolConds (n : Nat) : List Cond :=
  (List.range n).map fun i => v s!"a{i}"
private def conjunction (n : Nat) : Cond := .and (boolConds n)
private def hardCond : Cond := .cmp .eq (conjunction 3) (.or (boolConds 3))

private def smallVars : Vars :=
  [("p", { kind := .bool }), ("q", { kind := .bool })]

private def mixedConds : List Cond :=
  [v "p", .not (v "q"), .cmp .eq (v "p") (v "q"), .and [v "p", v "q"],
   .or [v "p", v "q"]]

-- The fallback agrees with exhaustive ordered representative selection on mixed
-- positive, negative, equality, and overlapping guards.
#guard match boundedConfigurations smallVars mixedConds,
    configurations smallVars mixedConds with
  | .ok a, .ok b => a == b
  | _, _ => false


#guard match boundedConfigurations smallVars [v "p", v "q"] with
  | .ok cs => cs == [[("p", .bool false), ("q", .bool false)],
      [("p", .bool true), ("q", .bool false)],
      [("p", .bool false), ("q", .bool true)],
      [("p", .bool true), ("q", .bool true)]]
  | _ => false

-- The first representative keeps the existing mixed-radix order.
#guard match boundedConfigurations smallVars [v "p"] with
  | .ok (ρ :: _) => decide (ρ = [("p", .bool false), ("q", .bool false)])
  | _ => false

-- A conjunction over nineteen booleans has two exact outcome vectors even though
-- its full region product exceeds the old enumeration budget.
#guard match boundedConfigurations (boolVars 19) [conjunction 19] with
  | .ok cs => cs.length == 2
  | _ => false
#guard match configurations (boolVars 19) [conjunction 19] with
  | .error (.budget n) => n == 524288
  | _ => false

-- Independent guards still hit the distinct-outcome resource cap.
#guard match boundedConfigurations (boolVars 13) (boolConds 13) with
  | .error (.cap n) => n == 4097
  | _ => false

-- A smaller cap remains an explicit failure, never an approximated success.
#guard match boundedConfigurations smallVars [v "p"] 0 with
  | .error (.cap n) => n == 1
  | _ => false

-- A product whose guard remains unknown until each leaf still fails explicitly
-- when the pruned search budget is exhausted.
#guard match boundedConfigurations (boolVars 3) [hardCond] 4096 4 with
  | .error (.budget n) => n == 8
  | _ => false

end Silmaril.Wasm.Wax.Full.Conditions.Tests
