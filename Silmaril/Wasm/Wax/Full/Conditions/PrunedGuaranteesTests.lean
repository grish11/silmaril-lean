module

import Silmaril.Wasm.Wax.Full.Conditions.PrunedGuarantees

namespace Silmaril.Wasm.Wax.Full.Conditions.PrunedGuaranteesTests

private def outcome (n : Nat) : Bool := n % 2 == 0

example : FixedOutcome outcome [0, 2, 4] true := by
  constructor
  · decide
  · intro x hx
    simp at hx
    rcases hx with rfl | rfl | rfl <;> decide
example : outcome (([0, 2, 4] : List Nat).head (by decide)) = true := by
  apply prune_first outcome (by decide)
  intro x hx
  simp at hx
  rcases hx with rfl | rfl | rfl <;> decide
example : Work ([[0, 1], [2], [3, 4]] : List (List Nat)) ≤
    (List.flatten [[0, 1], [2], [3, 4]]).length := by
  apply work_le_exhaustive
  simp [OrderedBlocks]
example : (List.map outcome [0, 1] : List Bool) =
    (List.map outcome [0, 1, 2, 3]).eraseDups := by
  apply parity_when_both_finish
  change (List.map outcome [0, 1] : List Bool) =
    (List.map outcome [0, 1, 2, 3]).eraseDups
  decide
example : Work ([[0], [1], [2]] : List (List Nat)) > 2 := by
  apply budget_exit_is_search_work
  decide

end Silmaril.Wasm.Wax.Full.Conditions.PrunedGuaranteesTests
