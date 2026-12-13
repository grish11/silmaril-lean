module

public import Silmaril.Machine.PomsetRun.Defs
public import Silmaril.Semantics.PwT.Denotation.Defs

/-! # Finite observations of named pomsets with transformers -/

@[expose] public section

namespace Silmaril.Machine.PwTTrace

open Semantics.PwT

/-- Every distinct name occurs once. Equal labels need not name the same event. -/
def Schedule (P : Model) (word : List Action) : Prop :=
  ∃ f : Fin word.length ≃ Occurrence P.events,
    (∀ i, P.label (f i).val = word.get i) ∧
    ∀ i j, P.dep (f i).val (f j).val → i < j

/-- The full support, including events whose output will be hidden, must be
jointly possible at a terminating, load-label-consistent world. -/
def Joint (P : Model) : Prop :=
  ∃ w, P.Agrees w ∧ P.termination.Holds w ∧ ∀ e ∈ P.events, (P.pre e).Holds w

variable {O S A : Type*}

/-- A batch can be empty. Projection happens after scheduling. -/
def Observes (P : Model) (emit : Action → List O) (out : List O) : Prop :=
  P.WF ∧ Joint P ∧ ∃ word, Schedule P word ∧ word.flatMap emit = out

/-- Full-support observations of a statement in the pinned Coq profile. -/
def StmtObserves (α : ThreadId) (s : Stmt) (emit : Action → List O) (out : List O) : Prop :=
  ∃ P, Denotes α s P ∧ Observes P emit out

/-- Keep the machine's transitions and compute each output batch from its PwT label. -/
def machineModel (M : Cslib.LTS S A) (label : A → Action) (emit : Action → List O) :
    PomsetRun.Model S A Action O :=
  ⟨M, label, emit ∘ label⟩

/-- A machine transition and the output of its PwT label. -/
def projectedStep (M : Cslib.LTS S A) (label : A → Action) (emit : Action → List O)
    (s : S) (batch : List O) (t : S) : Prop :=
  ∃ a, M.Tr s a t ∧ emit (label a) = batch

/-- The very actions that realize the schedule must take the machine between
the specified endpoints. This does not interpret the indexed transformer. -/
def Realizes (P : Model) (M : Cslib.LTS S A) (label : A → Action) (emit : Action → List O)
    (s : S) (out : List O) (t : S) : Prop :=
  P.WF ∧ Joint P ∧ ∃ actions, Schedule P (actions.map label) ∧
    M.MTr s actions t ∧ actions.flatMap (emit ∘ label) = out

end Silmaril.Machine.PwTTrace
