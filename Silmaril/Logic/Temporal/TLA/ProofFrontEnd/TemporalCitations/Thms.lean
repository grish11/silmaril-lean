module

public import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalCitations.Defs
public import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalInvariant.Thms
import Silmaril.Proofs.Logic.Temporal.TLA.ProofFrontEnd.TemporalCitations

namespace Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalCitations

open DataElab DataElab.Temporal TemporalInvariant

universe u

variable {V : Type u} {statement initialStep : Form noPrimitives}
    {preserveStep : Predicate noPrimitives}

/-- The imported goal holds at every valuation that satisfies the cited host
facts: they give the imported premises, and `InstanceTheorems.Import.valid`
gives the goal. -/
public theorem Citation.goal_holds (citation : Citation) (model : ProofFrontEnd.Interpretation V)
    (valuation : Valuation V) (facts : ∀ fact ∈ citation.facts, fact.holds model valuation) :
    citation.imported.host.goal.holds model valuation :=
  Proofs.Logic.Temporal.TLA.ProofFrontEnd.TemporalCitations.Citation.goal_holds citation model
    valuation facts

/-- A certificate whose initial leaf is `citation`. The cited host facts hold at
the rigid environment, and the evidence for the leaf receives the imported goal
and nothing else. The invariant rule gives the statement in every behavior. -/
public theorem Citation.sound_initial (citation : Citation)
    (certificate : Certificate statement initialStep preserveStep)
    (_bound : citation.Binds certificate .initial) (I : Temporal.Interpretation V noPrimitives)
    (ρ : RigidEnv V) (facts : ∀ s, ∀ fact ∈ citation.facts, fact.holds (proofModel I) ⟨ρ, s⟩)
    (initial : ∀ s, citation.imported.host.goal.holds (proofModel I) ⟨ρ, s⟩ →
      certificate.init.toStatePred I ρ s → certificate.invariant.toStatePred I ρ s)
    (preserve : ∀ s t, certificate.invariant.toStatePred I ρ s →
      (certificate.next.toAction I ρ).bracket (certificate.observation.eval I ρ) s t →
      certificate.primed.toAction I ρ s t)
    (prime : ∀ s t, certificate.primed.toAction I ρ s t → certificate.invariant.toStatePred I ρ t)
    (σ : Behavior (State V)) : (statement.toFormula I ρ).Sat σ :=
  certificate.sound I ρ
    ⟨fun s => initial s (citation.goal_holds _ _ (facts s)), preserve, prime⟩ σ

/-- A certificate whose preservation leaf is `citation`, as `sound_initial`. -/
public theorem Citation.sound_preserve (citation : Citation)
    (certificate : Certificate statement initialStep preserveStep)
    (_bound : citation.Binds certificate .preserve) (I : Temporal.Interpretation V noPrimitives)
    (ρ : RigidEnv V) (facts : ∀ s, ∀ fact ∈ citation.facts, fact.holds (proofModel I) ⟨ρ, s⟩)
    (initial : ∀ s, certificate.init.toStatePred I ρ s → certificate.invariant.toStatePred I ρ s)
    (preserve : ∀ s t, citation.imported.host.goal.holds (proofModel I) ⟨ρ, s⟩ →
      certificate.invariant.toStatePred I ρ s →
      (certificate.next.toAction I ρ).bracket (certificate.observation.eval I ρ) s t →
      certificate.primed.toAction I ρ s t)
    (prime : ∀ s t, certificate.primed.toAction I ρ s t → certificate.invariant.toStatePred I ρ t)
    (σ : Behavior (State V)) : (statement.toFormula I ρ).Sat σ :=
  certificate.sound I ρ
    ⟨initial, fun s t => preserve s t (citation.goal_holds _ _ (facts s)), prime⟩ σ

end Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalCitations
