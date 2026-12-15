module

public import Cslib.Foundations.Semantics.LTS.Basic
public import Silmaril.Machine.InfTrace.Defs
public import Silmaril.Semantics.Pomset.Core.Defs

/-! # Machine executions of labelled pomsets -/

@[expose] public section

namespace Silmaril.Machine.PomsetRun

open Semantics

universe u v w x y

/-- One action consumes one occurrence. Its pomset label and its observable
output can carry different information. An empty output hides a transition. -/
structure Model (S : Type u) (A : Type v) (L : Type w) (O : Type x) where
  lts : Cslib.LTS S A
  label : A → L
  emit : A → List O

variable {S : Type u} {A : Type v} {L : Type w} {O : Type x}

/-- Lift a list-emitting transition system without splitting steps. Even an
empty batch labels one occurrence. -/
def ofTrace (step : S → List O → S → Prop) : Model S (List O) (List O) O :=
  ⟨⟨step⟩, id, id⟩

/-- Forget the pomset and expose the output of a single machine transition. -/
def observedStep (M : Model S A L O) (s : S) (os : List O) (t : S) : Prop :=
  ∃ a, M.lts.Tr s a t ∧ M.emit a = os

/-- A complete finite schedule and its execution share the same action word. -/
def Runs (M : Model S A L O) (P : Pomset.{y} L) (s : S) (actions : List A) (t : S) : Prop :=
  P.IsLinearization (actions.map M.label) ∧ M.lts.MTr s actions t

/-- Existential scheduling. The endpoint need not be terminal. -/
def Accepts (M : Model S A L O) (P : Pomset.{y} L) (s : S) (os : List O) (t : S) : Prop :=
  ∃ actions, Runs M P s actions t ∧ actions.flatMap M.emit = os

/-- The whole pomset can execute from this state. -/
def Executable (M : Model S A L O) (P : Pomset.{y} L) (s : S) : Prop :=
  ∃ os t, Accepts M P s os t

/-- Execute a downward-closed part of a possibly infinite pomset. Its finite
linearization ensures finiteness. No extension to a full run is required. -/
def PrefixAccepts (M : Model S A L O) (P : Pomset.{y} L) (s : S) (os : List O) (t : S) : Prop :=
  ∃ D : P.FinitePrefix, Accepts M D.toPomset s os t

/-- One infinite execution. The bijection requires every occurrence to be
scheduled exactly once. It imposes no fairness on other enabled transitions. -/
structure OmegaRun (M : Model S A L O) (P : Pomset.{y} L) (e : ℕ ≃ P.E)
    (action : ℕ → A) (state : ℕ → S) : Prop where
  ordered : ∀ i j, P.lt (e i) (e j) → i < j
  labels : ∀ i, P.label (e i) = M.label (action i)
  steps : ∀ i, M.lts.Tr (state i) (action i) (state (i + 1))

variable {M : Model S A L O} {P : Pomset.{y} L}
variable {e : ℕ ≃ P.E} {action : ℕ → A} {state : ℕ → S}

/-- Forget the order and labels while retaining each state and output batch. -/
def OmegaRun.toInfRuns (h : OmegaRun M P e action state) :
    InfTrace.InfRuns (observedStep M) (state 0) where
  states := state
  events i := M.emit (action i)
  initial_eq := rfl
  coherent i := ⟨action i, h.steps i, rfl⟩

end Silmaril.Machine.PomsetRun
