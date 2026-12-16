module

public import Silmaril.SSA.AssertionCompleteness.Targets.Defs

/-!
# Unrestricted inputs and partial actions in Neel Krishnaswami's C3

Every interpretation admits a second one with the same types, values
and scheduler but faults at all other instructions.
-/

@[expose] public section

namespace Silmaril.SSA.AssertionFlowcharts.Partial

open _root_.SSA Ref Nom AssertionCompleteness

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} (I : Model N S W)

open Classical in
/-- Keep the scheduler's instruction. Its result type has two
different inhabitants, so it cannot be a unit-returning action. -/
noncomputable def faults : Machine N (actSigOf S I.base) W where
  step a w := if a.kind = I.sched.ch.kind then I.mach.step a w else none

/-- Change the real steps alone. -/
noncomputable abbrev faulting : Model N S W :=
  { I with
    mach := faults I
    sched := { I.sched with step_eq := fun w => by simp [faults, I.sched.step_eq] } }

/-- This instance of C3 puts no restrictions on inputs, exits or models. -/
def language (S : Sig) : Language (id : Interpretation S → _) where
  Pre _ := Unit
  Post _ _ := Unit
  pre _ _ _ := .top
  post i Γ l _ := Pointers.unrestricted i.model Γ l

/-- Silent return or silent divergence, with no action at the root. -/
def Leaf {Act X : Type} {R : Act → Type} (t : Tree R X) : Prop :=
  t = ⊥ ∨ ∃ x, t = Tree.ret x

end Silmaril.SSA.AssertionFlowcharts.Partial
