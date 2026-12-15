module

public import Silmaril.Semantics.While.Syntax.Defs
public import Silmaril.Semantics.Brookes.While.Defs

/-!
# WHILE folds into finite Brookes transition traces

Both folds return `Behavior Store Unit`, closed under stuttering and mumbling.
Their accepted words may have gaps where the environment can intervene.
`Behavior.completes` observes contiguous finite termination. The folds retain
the open words so that another thread can fill a gap in a parallel context.

An atom handler supplies a command and a guard handler supplies a Boolean
behavior. Neither handler has to be atomic. Use `Brookes.While.effect` for
a single relational update and `Brookes.While.test` for an atomic read-only
test. The folds make no choice of expression semantics or fairness policy.
-/

@[expose] public section

namespace Silmaril.Semantics.While.Brookes

open Silmaril.Semantics.Brookes (Behavior Command)
open Silmaril.Semantics.Brookes.While (branch loop)
open Syntax (Cmd PCmd)

universe u v w

variable {A : Type u} {G : Type v} {Store : Type w}

/-- Interpret a sequential program, keeping open joins even after guards. -/
def denote (atom : A → Command Store) (guard : G → Behavior Store Bool) (cmd : Cmd A G) :
    Command Store :=
  Cmd.fold Command.skip atom Command.seq (fun g => branch (guard g))
    (fun g => loop (guard g)) cmd

/-- Fork by shuffling the open words of both children and closing the result. -/
def denotePar (atom : A → Command Store) (guard : G → Behavior Store Bool) (cmd : PCmd A G) :
    Command Store :=
  PCmd.fold Command.skip atom Command.seq (fun g => branch (guard g))
    (fun g => loop (guard g)) Command.parallel cmd

end Silmaril.Semantics.While.Brookes
