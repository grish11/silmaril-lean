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
      projectReply project (first heap request) = second (project heap) request)
    (fuel : Nat) (frame : Frame) (heap : H) :
    (run first fuel frame heap).map id project = run second fuel frame (project heap) :=
  Proofs.Languages.Python.Core.Closure.Generator.run_project project first second agrees fuel frame heap

/-- A loop yield commits exactly the suffix after that yield. In particular,
when the suffix is empty the next decision clears it without pulling; only
then can the next decision request another item from the same cursor. -/
theorem decide_loop_yield (frame : Frame) (loop : Loop) (operand : Read)
    (rest : List Step) (value : Local) (read : frame.read operand = .ok value) :
    decide { frame with loop := some { loop with pending := some (.yieldValue operand :: rest) } } =
      .ok (.yielded value { frame with loop := some { loop with pending := some rest } }) := by
  have reached : ({ frame with loop := some { loop with pending := some (.yieldValue operand :: rest) } }).read operand = .ok value := by
    cases operand <;> exact read
  simp only [decide, decideStep, reached]
  rfl

theorem decide_loop_suffix_finished (frame : Frame) (loop : Loop) :
    decide { frame with loop := some { loop with pending := some [] } } =
      .ok (.proceed { frame with loop := some { loop with pending := none } }) := rfl

end Silmaril.Languages.Python.Core.Closure.Generator
