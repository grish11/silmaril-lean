module

public import Silmaril.Languages.Python.Core.Closure.Generator.Defs
import Silmaril.Proofs.Languages.Python.Core.Closure.Generator.Projection

public section

namespace Silmaril.Languages.Python.Core.Closure.Generator

/-- A reached generator prefix projects exactly when each checked request
projects. The state includes the suspended instruction suffix on yield. -/
theorem run_project {H K Error : Type} (project : H → K)
    (first : H → Request → EStateM.Result Error H Reply)
    (second : K → Request → EStateM.Result Error K Reply)
    (agrees : ∀ heap request,
      (match first heap request with
        | .ok response reached => .ok response (project reached)
        | .error error reached => .error error (project reached)) = second (project heap) request)
    (fuel : Nat) (frame : Frame) (heap : H) :
    (run first fuel frame heap).map id project = run second fuel frame (project heap) :=
  Proofs.Languages.Python.Core.Closure.Generator.run_project project first second agrees fuel frame heap

end Silmaril.Languages.Python.Core.Closure.Generator
