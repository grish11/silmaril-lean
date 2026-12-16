module

public import Silmaril.SSA.AssertionFlowcharts.PureLoop.Defs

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

variable {Γ : Ctx S} {l : S.LTy} {k : S.CTy}

/-- Syntactic absence of real actions. Pure tests and nested fixes are permitted. -/
abbrev Pure (t : LTm S Γ l k) := fragment True (fun _ => False) t

/-- Replace each instruction and its continuation by a silent back edge.
This transformation is used only where no instruction is reachable. -/
def cut {Γ : Ctx S} {l : S.LTy} {k : S.CTy} : LTm S Γ l k → LTm S Γ l k
  | .stoup => .stoup
  | .fst t => .fst (cut t)
  | .snd t => .snd (cut t)
  | .pair s t => .pair (cut s) (cut t)
  | .top => .top
  | .lam r => .lam (cut r)
  | .fix s t => .fix (cut s) (cut t)
  | .app t v => .app (cut t) v
  | .let_ v r => .let_ v (cut r)
  | .op .. => .app (.fix .stoup (.snd .stoup)) .unit
  | .letpair v r => .letpair v (cut r)
  | .case v r s => .case v (cut r) (cut s)
  | .abort v => .abort v
  | .slet t u => .slet (cut t) (cut u)

/-- Pure restriction of the unconditional C3 question, with the same
syntax of nested fixes and record labels as the general question. -/
def PureC3At (Γ : Ctx S) (l : S.LTy) (i : Interpretation S)
    (sg : Specs i.model) (e : EffAlg i.model) : Prop :=
  ∀ r s : Reg S Γ l, Pure r → Pure s → (∀ j, (language S).Valid j () r s ()) →
    PureLoop.Control { sg with ax := fun _ _ _ _ => False } e
      (Pointers.unrestricted i.model Γ l) (realize i.model r) (realize i.model s) .top

end Silmaril.SSA.AssertionFlowcharts.Partial
