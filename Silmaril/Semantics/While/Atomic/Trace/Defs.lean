module

public import Silmaril.Semantics.While.Atomic.Defs
public import Silmaril.Semantics.While.Brookes.Defs

/-! # Atomic expressions on finite Brookes traces

Each guard samples one store. The environment may intervene before the
chosen arm or loop body runs. Parallel composition shuffles open traces on
the shared store. A closed completion requires a contiguous execution. -/

@[expose] public section

namespace Silmaril.Semantics.While.Atomic.Trace

open Silmaril.Semantics.Brookes (Command Behavior)

variable {ι V X : Type*}

def observe (b : BExpr ι V) : Behavior (Store ι V) Bool :=
  Semantics.Brookes.While.test (test b)

variable [DecidableEq ι] (extra : X → Store ι V → Store ι V)

def act (a : Atom ι V X) : Command (Store ι V) :=
  Semantics.Brookes.While.effect fun s t => t = step extra a s

def denote (p : Program ι V X) : Command (Store ι V) :=
  While.Brookes.denote (act extra) observe p

def denotePar (p : PProgram ι V X) : Command (Store ι V) :=
  While.Brookes.denotePar (act extra) observe p

def increment (x : ι) : Atom ι UInt8 Empty :=
  .assign x (.bin (· + ·) (.var x) (.val 1))

/-- Both threads increment the same byte. -/
def increments (x : ι) : PProgram ι UInt8 Empty :=
  .par (.atom (increment x)) (.atom (increment x))

/-- An alternative granularity. Read once, then write using the saved byte.
The bind permits interference between the two store transitions. -/
def splitIncrement (x : ι) : Command (Store ι UInt8) :=
  let read : Behavior (Store ι UInt8) UInt8 := Behavior.atomic fun s t b => t = s ∧ b = s x
  read.bind fun b => Semantics.Brookes.While.effect fun s t => t = Function.update s x (b + 1)

end Silmaril.Semantics.While.Atomic.Trace
