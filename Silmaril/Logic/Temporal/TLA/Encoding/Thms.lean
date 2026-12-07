module

public import Silmaril.Logic.Temporal.TLA.Encoding.Defs
public import Silmaril.Logic.Temporal.TLA.Kernel.Thms
import Silmaril.Proofs.Logic.Temporal.TLA.Encoding

/-! # Agreement from checked tables, and what it transports

A client with a finite reference state type uses `Agreement.of_tables`: the
kernel decides the imported `initials` and `transitions` over a `Bounded`
domain that lists a code for every reference state, and the client proves
that the reference relations are membership in those tables.

`Agreement` alone gives `reachable_enc`: every reference-reachable state is
encoded by an imported-reachable state. The converse, `reachable_iff`, and
`invariant_iff` also need `Closed`.

`Agreement.bracket` adds whole-state stuttering on both sides when the
observation determines the kernel state and the encoding is injective;
`reachable_stutter` says stuttering adds no reachable states.
-/

public section

namespace Silmaril.Logic.Temporal.TLA

open Silmaril.Proofs.Logic.Temporal.TLA

/-- Stuttering steps reach no new states. -/
theorem reachable_stutter {T : Type} (init : StatePred T) (next : Action T) (s : T) :
    Reachable init (fun s t => next s t ∨ s = t) s ↔ Reachable init next s :=
  Encoding.reachable_stutter init next s

namespace Kernel

variable {Γ : Scope} {S Node : Type} {ρ : RigidEnv Γ} {initial : StatePredicate Γ}
  {step : StepPredicate Γ} {enc : S → State Γ} {init : TLA.StatePred S} {next : TLA.Action S}

/-- `Agreement` from exhaustive tables. `code` lists every reference state in
`domain`, whose valuation of that code is the encoding. The two table
equations are the kernel-decided part; `init_mem` and `next_mem` relate the
reference system to the tables. -/
theorem Agreement.of_tables (domain : Bounded Γ Node) (code : S → Node)
    (complete : ∀ s, code s ∈ domain.states)
    (valuation_code : ∀ s, domain.valuation (code s) = enc s)
    {initTable : List Node} {stepTable : List (Node × Node)}
    (initials_eq : domain.initials ρ initial = initTable)
    (transitions_eq : domain.transitions ρ step = stepTable)
    (init_mem : ∀ s, init s ↔ code s ∈ initTable)
    (next_mem : ∀ s t, next s t ↔ (code s, code t) ∈ stepTable) :
    Agreement ρ initial step enc init next :=
  Encoding.agreement_of_tables domain code complete valuation_code initials_eq transitions_eq
    init_mem next_mem

/-- Every reference-reachable state is encoded by an imported-reachable state.
This direction needs no closure. -/
theorem Agreement.reachable_enc (h : Agreement ρ initial step enc init next) {s : S}
    (hs : Reachable init next s) :
    Reachable (initial.toStatePred.eval ρ) (step.toAction ρ) (enc s) :=
  Encoding.reachable_enc h hs

/-- With closure, the imported-reachable states are exactly the encoded
reference-reachable states. -/
theorem Agreement.reachable_iff (h : Agreement ρ initial step enc init next)
    (closed : Closed ρ initial step enc) (σ : State Γ) :
    Reachable (initial.toStatePred.eval ρ) (step.toAction ρ) σ ↔
      ∃ s, Reachable init next s ∧ enc s = σ :=
  Encoding.reachable_iff h closed σ

/-- With closure, a kernel state invariant holds on the imported-reachable
states iff it holds at the encoding of every reference-reachable state. -/
theorem Agreement.invariant_iff (h : Agreement ρ initial step enc init next)
    (closed : Closed ρ initial step enc) (inv : State Γ → Prop) :
    (∀ σ, Reachable (initial.toStatePred.eval ρ) (step.toAction ρ) σ → inv σ) ↔
      ∀ s, Reachable init next s → inv (enc s) :=
  Encoding.invariant_iff h closed inv

/-- A reference invariant, carried to every imported-reachable state. -/
theorem Agreement.invariant (h : Agreement ρ initial step enc init next)
    (closed : Closed ρ initial step enc) {inv : S → Prop}
    (hinv : ∀ s, Reachable init next s → inv s) {σ : State Γ}
    (hσ : Reachable (initial.toStatePred.eval ρ) (step.toAction ρ) σ) :
    ∃ s, enc s = σ ∧ inv s :=
  ((h.invariant_iff closed fun σ => ∃ s, enc s = σ ∧ inv s).2
    fun s hs => ⟨s, rfl, hinv s hs⟩) σ hσ

/-- `[step]_observe` for a full observation is the reference step or a
reference stutter. -/
theorem Agreement.bracket {X : Type} [DecidableEq X] (h : Agreement ρ initial step enc init next)
    (injective : Function.Injective enc) (observe : StateExpr Γ X)
    (full : ∀ ⦃σ τ⦄, observe ρ σ = observe ρ τ → σ = τ) :
    Agreement ρ initial (step.bracket observe) enc init (fun s t => next s t ∨ s = t) :=
  Encoding.agreement_bracket h injective observe full

/-- Whole-state stuttering stays on encoded states. -/
theorem Closed.bracket {X : Type} [DecidableEq X] (closed : Closed ρ initial step enc)
    (observe : StateExpr Γ X) (full : ∀ ⦃σ τ⦄, observe ρ σ = observe ρ τ → σ = τ) :
    Closed ρ initial (step.bracket observe) enc :=
  Encoding.closed_bracket closed observe full

end Kernel

end Silmaril.Logic.Temporal.TLA
