module

public import Silmaril.Logic.Milawa.ClauseRewrite.Live.GroundRuntime.Defs

public section

namespace Silmaril.Milawa.ClauseRewrite.Live.GroundRuntime.Proofs

open Level8.Ground (Evaluation)

theorem attempt_of_run {ctx : Context} {depth : Nat} {term : Term} {value : Object}
    {evaluation : Evaluation ctx term value}
    (run : Evaluation.run ctx depth term = some ⟨value, evaluation⟩) :
    attempt ctx depth term = some (some value) := by
  rw [attempt.eq_def, run]

theorem attempt_join (ctx : Context) (depth : Nat) (term : Term) :
    (attempt ctx depth term).join = (Evaluation.run ctx depth term).map Sigma.fst := by
  rw [attempt.eq_def]
  split
  · rename_i value evaluation run
    rw [run]
    rfl
  · rename_i run
    rw [run]
    have drop (status : Option Unit) : (status.map (fun _ => (none : Option Object))).join = none := by
      cases status <;> rfl
    exact drop _

end Silmaril.Milawa.ClauseRewrite.Live.GroundRuntime.Proofs
