module

public import Silmaril.Semantics.ElgotMonads.Parallel.Thms
public import Silmaril.SSA.Isotope.LetPar.Interpretation.Defs

/-! # Unit computations for WHILE in the LetIter and LetParIter models -/

@[expose] public section

namespace Silmaril.Isotope.LetParIter.While

variable {m : Type → Type} [Monad m]

/-- Left is false (exit). Right is true (enter the body). Both outcomes retain
all effects of evaluating the guard. -/
abbrev Test := Unit ⊕ Unit

def branch (g : m Test) (yes no : m Unit) : m Unit :=
  g >>= Sum.elim (fun _ => no) (fun _ => yes)

def seq (x y : m Unit) : m Unit := x >>= fun _ => y

/-- Join both computations with the supplied product and discard only the tuple. -/
def fork (P : Parallel.ParOp m) (x y : m Unit) : m Unit :=
  P x y >>= fun _ => pure ()

/-- Each visit tests again. Only a completed body can request feedback. -/
def step (g : m Test) (b : m Unit) (_ : Unit) : m Test :=
  g >>= Sum.elim (fun _ => pure (.inl ())) (fun _ => b >>= fun _ => pure (.inr ()))

def loop [Elgot.Iterate m] (g : m Test) (b : m Unit) : m Unit :=
  Elgot.iter (step g b) ()

/-- In the deterministic partial-state model, the feedback wire also carries
the current store. The guard can change it on either edge. -/
abbrev PartialState (σ : Type) := StateT σ Part

end Silmaril.Isotope.LetParIter.While
