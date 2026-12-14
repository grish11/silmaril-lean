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

end Silmaril.Wasm.Execution.ForthFunctions.Models
