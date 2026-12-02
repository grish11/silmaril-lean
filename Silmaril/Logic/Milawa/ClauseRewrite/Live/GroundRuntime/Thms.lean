module

public import Silmaril.Logic.Milawa.ClauseRewrite.Live.GroundRuntime.Defs
import Silmaril.Proofs.Logic.Milawa.ClauseRewrite.Live.GroundRuntime

public section

namespace Silmaril.Milawa.ClauseRewrite.Live.GroundRuntime

open Level8.Ground (Evaluation)

/-- A value and its evaluation from the landed evaluator survive unchanged. -/
theorem attempt_of_run {ctx : Context} {depth : Nat} {term : Term} {value : Object}
    {evaluation : Evaluation ctx term value}
    (run : Evaluation.run ctx depth term = some ⟨value, evaluation⟩) :
    attempt ctx depth term = some (some value) :=
  Proofs.attempt_of_run run

/-- Erasing the distinction between hard error and miss recovers the landed
evaluator's value projection. -/
theorem attempt_join (ctx : Context) (depth : Nat) (term : Term) :
    (attempt ctx depth term).join = (Evaluation.run ctx depth term).map Sigma.fst :=
  Proofs.attempt_join ctx depth term

end Silmaril.Milawa.ClauseRewrite.Live.GroundRuntime
