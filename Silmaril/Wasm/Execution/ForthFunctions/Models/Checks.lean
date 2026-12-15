module

public import Silmaril.Wasm.Execution.ForthFunctions.Models.Examples
public import Silmaril.Wasm.Execution.ForthFunctions.Models.Thms
import Silmaril.Proofs.Wasm.Execution.ForthFunctions.Models.Example

/-! # Equations that hold in both modules and one that separates them -/

public section

namespace Silmaril.Wasm.Execution.ForthFunctions.Models

theorem satisfies_implementation (b : Bool) :
    (publicModel b).Sat (observe operational) implementation :=
  Proofs.Wasm.Execution.ForthFunctions.Models.satisfies_implementation b

theorem separates :
    (publicModel false).Sat (observe operational) addsThree ∧
      ¬(publicModel true).Sat (observe operational) addsThree :=
  Proofs.Wasm.Execution.ForthFunctions.Models.separates

/-- Restoring the input stack does not hide allocation from a full-store observer. -/
theorem cannot_discard_allocation : ¬gcModel.Sat (typed .general operational) discardAllocation :=
  Proofs.Wasm.Execution.ForthFunctions.Models.cannot_discard_allocation

/-- A common mutation invalidates an equality proved at a single input store. -/
theorem not_prefix_congruence :
    let obs := (observe operational).behavior (exampleLink false)
    obs Realization.word = obs constantPair ∧
      obs (setFive ++ Realization.word) ≠ obs (setFive ++ constantPair) :=
  Proofs.Wasm.Execution.ForthFunctions.Models.not_prefix_congruence

end Silmaril.Wasm.Execution.ForthFunctions.Models
