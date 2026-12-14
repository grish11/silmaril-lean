module

public import Silmaril.SSA.Isotope.LetParIter.While.Translation.Defs
public import Silmaril.Semantics.Brookes.Defs
public import Silmaril.Semantics.While.Atomic.Defs

/-! # Sequential WHILE on total stores with partial iteration

Leaves always return. The existing Elgot instance of `StateT σ Part`
selects the least solution for loops. This backend supplies no parallel
operation. The agreement predicates observe finite returns with no external
interference, retaining guard outcomes and the entire final store. -/

@[expose] public section

namespace Silmaril.Isotope.LetParIter.While.Atomic

open Silmaril.Semantics.Brookes (Command Behavior)

variable {σ : Type}

/-- Equality of finite closed observations for every starting store. -/
def Agrees (p : PartialState σ Unit) (q : Command σ) : Prop :=
  ∀ s t, ((), t) ∈ p.run s ↔ q.completes s t ()

/-- Compare both guard outcomes, including any changes to the store. -/
def GuardAgrees (p : PartialState σ Test) (q : Behavior σ Bool) : Prop :=
  ∀ s t (b : Bool), ((if b then .inr () else .inl ()), t) ∈ p.run s ↔ q.completes s t b

open Semantics.While (Atom BExpr Program)
open Semantics.While.Atomic (Store)

variable {ι V : Type} {X : Type*}

def observe (b : BExpr ι V) : PartialState (Store ι V) Test :=
  fun s => Part.some (Semantics.While.Atomic.guard b s, s)

@[simp] theorem observe_run (b : BExpr ι V) (s : Store ι V) :
    (observe b).run s = Part.some (Semantics.While.Atomic.guard b s, s) := rfl

variable [DecidableEq ι] (extra : X → Store ι V → Store ι V)

def act (a : Atom ι V X) : PartialState (Store ι V) Unit :=
  fun s => Part.some ((), Semantics.While.Atomic.step extra a s)

@[simp] theorem act_run (a : Atom ι V X) (s : Store ι V) :
    (act extra a).run s = Part.some ((), Semantics.While.Atomic.step extra a s) := rfl

noncomputable def denote (c : Program ι V X) : PartialState (Store ι V) Unit :=
  LetParIter.While.eval (act extra) observe c

/-- Decrement a byte until it reaches zero. -/
def countdown (x : ι) : Program ι UInt8 Empty :=
  .whileDo (.rel (· != ·) (.var x) (.val 0))
    (.atom (.assign x (.bin (· - ·) (.var x) (.val 1))))

end Silmaril.Isotope.LetParIter.While.Atomic
