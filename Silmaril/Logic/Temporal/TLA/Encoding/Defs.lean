module

public import Silmaril.Logic.Temporal.TLA.Kernel.Defs

/-! # Imported kernel systems against a typed reference system

A client relates an imported pair (`initial`, `step`) of kernel predicates to
a reference system (`init`, `next`) over a Lean type `S`, through an encoding
`enc : S → Kernel.State Γ`.

* `Agreement` holds on the image of `enc` only: it says nothing about kernel
  states that encode no reference state.
* `Closed` says the imported formulas never leave that image. It is a separate
  hypothesis, because an import can agree on the image and still have initial
  states or steps outside it.

`Thms` derives `Agreement` from exhaustively checked `Kernel.Bounded` tables
and, from both hypotheses together, transports reachability and state
invariants. See `docs/projects/tla-quint-import.md`.
-/

@[expose] public section

namespace Silmaril.Logic.Temporal.TLA

universe u

/-- States reachable from `init` by finitely many `next` steps. -/
inductive Reachable {S : Type u} (init : StatePred S) (next : Action S) : S → Prop
  | init {s : S} : init s → Reachable init next s
  | step {s t : S} : Reachable init next s → next s t → Reachable init next t

namespace Kernel

variable {Γ : Scope} {S : Type}

/-- On encoded states, the imported predicates at rigid environment `ρ` are
exactly the reference initial states and steps. -/
structure Agreement (ρ : RigidEnv Γ) (initial : StatePredicate Γ) (step : StepPredicate Γ)
    (enc : S → State Γ) (init : TLA.StatePred S) (next : TLA.Action S) : Prop where
  init_iff : ∀ s, init s ↔ initial.toStatePred.eval ρ (enc s)
  step_iff : ∀ s t, next s t ↔ step.toAction ρ (enc s) (enc t)

/-- The imported initial states, and the imported successors of encoded states,
are encoded states. -/
structure Closed (ρ : RigidEnv Γ) (initial : StatePredicate Γ) (step : StepPredicate Γ)
    (enc : S → State Γ) : Prop where
  init : ∀ σ, initial.toStatePred.eval ρ σ → ∃ s, enc s = σ
  step : ∀ s τ, step.toAction ρ (enc s) τ → ∃ t, enc t = τ

end Kernel

end Silmaril.Logic.Temporal.TLA
