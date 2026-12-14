module

public import Silmaril.Semantics.Brookes.Iteration.Defs
public import Silmaril.Semantics.Brookes.Divergence.Defs

/-!
# WHILE operations on finite transition traces

[Brookes (1996), §6](https://doi.org/10.1006/inco.1996.0056).
Use `Command.skip`, `Command.seq` and `Command.parallel` directly. Parallel
shuffles both operands' open words on a shared store, then closes under
stuttering and mumbling. A closed termination observation is
`Behavior.completes`. It requires a contiguous run of the merged word.

A guard is a Boolean-valued behavior. Only `test` assumes a total atomic,
read-only predicate. The join after a guard admits interference even when the
guard is atomic. Iteration collects finite returns. Absence of a return alone
cannot distinguish blocking from divergence.
-/

@[expose] public section

namespace Silmaril.Semantics.Brookes.While

universe u v

variable {Store : Type u} {A : Type v}

/-- A single store action, possibly partial or nondeterministic. -/
def effect (step : Store → Store → Prop) : Command Store :=
  Behavior.atomic fun s t _ => step s t

/-- Sample the predicate once, leaving the store unchanged. -/
def test (p : Store → Bool) : Behavior Store Bool :=
  Behavior.atomic fun s t b => t = s ∧ b = p s

/-- Select the arm by the returned Boolean, even if the store has since changed. -/
def branch (g : Behavior Store Bool) (yes no : Behavior Store A) : Behavior Store A :=
  g.bind fun b => if b then yes else no

/-- On true, complete the body before retesting. On false, exit immediately. -/
def round (g : Behavior Store Bool) (body : Command Store) (_ : Unit) :
    Behavior Store (Unit ⊕ Unit) :=
  branch g (body.bind fun _ => Behavior.ret (.inr ())) (Behavior.ret (.inl ()))

/-- The finite completed behavior of a pre-test loop. -/
def loop (g : Behavior Store Bool) (body : Command Store) : Command Store :=
  Behavior.iterate (round g body) ()

/-- One contiguous passage through a true guard and the body. -/
def continues (g : Behavior Store Bool) (body : Command Store) (s t : Store) : Prop :=
  ∃ m, g.completes s m true ∧ body.completes m t ()

/-- A machine for `loop (test p) Command.skip`. Every poll is a visible
identity edge, even when consecutive samples agree. -/
def poll (p : Store → Bool) : Divergence.Machine Store (Option (Unit ⊕ Unit)) Unit :=
  Divergence.Machine.iterate (.pure ()) fun _ =>
    (Divergence.Round.atomic fun s t b => t = s ∧ b = p s).map
      (fun (b : Bool) => if b then .inr () else .inl ())

end Silmaril.Semantics.Brookes.While
