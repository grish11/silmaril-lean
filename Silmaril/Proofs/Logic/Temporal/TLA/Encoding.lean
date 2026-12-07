module

public import Silmaril.Logic.Temporal.TLA.Encoding.Defs
import Silmaril.Logic.Temporal.TLA.Kernel.Thms

public section

namespace Silmaril.Proofs.Logic.Temporal.TLA.Encoding

open Silmaril.Logic.Temporal.TLA
open Silmaril.Logic.Temporal.TLA.Kernel

variable {Γ : Scope} {S Node : Type} {ρ : RigidEnv Γ} {initial : StatePredicate Γ}
  {step : StepPredicate Γ} {enc : S → State Γ} {init : StatePred S} {next : Action S}

theorem agreement_of_tables (domain : Bounded Γ Node) (code : S → Node)
    (complete : ∀ s, code s ∈ domain.states)
    (valuation_code : ∀ s, domain.valuation (code s) = enc s)
    {initTable : List Node} {stepTable : List (Node × Node)}
    (initials_eq : domain.initials ρ initial = initTable)
    (transitions_eq : domain.transitions ρ step = stepTable)
    (init_mem : ∀ s, init s ↔ code s ∈ initTable)
    (next_mem : ∀ s t, next s t ↔ (code s, code t) ∈ stepTable) :
    Agreement ρ initial step enc init next where
  init_iff s := by
    rw [init_mem, ← initials_eq, Bounded.mem_initials, valuation_code]
    simp only [complete, true_and]
  step_iff s t := by
    rw [next_mem, ← transitions_eq, Bounded.mem_transitions, valuation_code, valuation_code]
    simp only [complete, true_and]

theorem reachable_enc (h : Agreement ρ initial step enc init next) {s : S}
    (hs : Reachable init next s) :
    Reachable (initial.toStatePred.eval ρ) (step.toAction ρ) (enc s) := by
  induction hs with
  | init hs => exact .init ((h.init_iff _).1 hs)
  | step _ hst ih => exact ih.step ((h.step_iff _ _).1 hst)

theorem reachable_iff (h : Agreement ρ initial step enc init next)
    (closed : Closed ρ initial step enc) (σ : State Γ) :
    Reachable (initial.toStatePred.eval ρ) (step.toAction ρ) σ ↔
      ∃ s, Reachable init next s ∧ enc s = σ := by
  constructor
  · intro hσ
    induction hσ with
    | init hσ =>
      obtain ⟨s, rfl⟩ := closed.init _ hσ
      exact ⟨s, .init ((h.init_iff s).2 hσ), rfl⟩
    | step _ hστ ih =>
      obtain ⟨s, hs, rfl⟩ := ih
      obtain ⟨t, rfl⟩ := closed.step s _ hστ
      exact ⟨t, hs.step ((h.step_iff s t).2 hστ), rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact reachable_enc h hs

theorem invariant_iff (h : Agreement ρ initial step enc init next)
    (closed : Closed ρ initial step enc) (inv : State Γ → Prop) :
    (∀ σ, Reachable (initial.toStatePred.eval ρ) (step.toAction ρ) σ → inv σ) ↔
      ∀ s, Reachable init next s → inv (enc s) := by
  refine ⟨fun hinv s hs => hinv _ (reachable_enc h hs), fun hinv σ hσ => ?_⟩
  obtain ⟨s, hs, rfl⟩ := (reachable_iff h closed σ).1 hσ
  exact hinv s hs

theorem reachable_stutter {T : Type} (init : StatePred T) (next : Action T) (s : T) :
    Reachable init (fun s t => next s t ∨ s = t) s ↔ Reachable init next s := by
  constructor
  · intro hs
    induction hs with
    | init hs => exact .init hs
    | step _ hst ih =>
      rcases hst with hst | rfl
      · exact ih.step hst
      · exact ih
  · intro hs
    induction hs with
    | init hs => exact .init hs
    | step _ hst ih => exact ih.step (.inl hst)

theorem agreement_bracket {X : Type} [DecidableEq X] (h : Agreement ρ initial step enc init next)
    (injective : Function.Injective enc) (observe : Kernel.StateExpr Γ X)
    (full : ∀ ⦃σ τ⦄, observe ρ σ = observe ρ τ → σ = τ) :
    Agreement ρ initial (step.bracket observe) enc init (fun s t => next s t ∨ s = t) where
  init_iff := h.init_iff
  step_iff s t := by
    rw [Predicate.bracket_full _ _ _ _ _ full, h.step_iff]
    exact or_congr Iff.rfl ⟨congrArg enc, fun e => injective e⟩

theorem closed_bracket {X : Type} [DecidableEq X] (closed : Closed ρ initial step enc)
    (observe : Kernel.StateExpr Γ X) (full : ∀ ⦃σ τ⦄, observe ρ σ = observe ρ τ → σ = τ) :
    Closed ρ initial (step.bracket observe) enc where
  init := closed.init
  step s τ hτ := by
    rcases (Predicate.bracket_full _ _ _ _ _ full).1 hτ with hτ | rfl
    · exact closed.step s τ hτ
    · exact ⟨s, rfl⟩

end Silmaril.Proofs.Logic.Temporal.TLA.Encoding
