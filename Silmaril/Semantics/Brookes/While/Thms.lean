module

public import Silmaril.Semantics.Brookes.While.Defs
public import Silmaril.Semantics.Brookes.Divergence.Thms
public import Mathlib.Logic.Relation
import Silmaril.Proofs.Semantics.Brookes.While.Finite
import Silmaril.Proofs.Semantics.Brookes.While.Poll

/-!
# Finite WHILE observations and possible divergence

For sequence and parallel use `Command.seq_completes_iff` and
`Command.parallel_completes_iff`. Only the merged word in the latter must
run contiguously. For loops, `loop_least` orders *all* completed words and
`loop_completes_iff` observes only executions without outside interference.

An infinite run needs its own machine witness. The polling example has the
same finite projection as the indicated loop and can take infinitely many
visible steps from a store satisfying the predicate. No fairness or general
divergence test for a finite behavior is assumed.
-/

public section

namespace Silmaril.Semantics.Brookes.While

universe u v

variable {Store : Type u} {A : Type v} {s t : Store}
variable {g : Behavior Store Bool} {body : Command Store}

theorem effect_completes_iff {step : Store → Store → Prop} :
    (effect step).completes s t () ↔ step s t :=
  Behavior.atomic_completes_iff

theorem test_completes_iff {p : Store → Bool} {b : Bool} :
    (test p).completes s t b ↔ t = s ∧ b = p s :=
  Behavior.atomic_completes_iff

theorem branch_completes_iff {yes no : Behavior Store A} {a : A} :
    (branch g yes no).completes s t a ↔
      (∃ m, g.completes s m true ∧ yes.completes m t a) ∨
      (∃ m, g.completes s m false ∧ no.completes m t a) :=
  Proofs.Semantics.Brookes.While.branch_completes_iff

/-- One guard call decides whether to run the body and retest. -/
theorem loop_unfold (g : Behavior Store Bool) (body : Command Store) :
    loop g body = branch g (Command.seq body (loop g body)) Command.skip :=
  Proofs.Semantics.Brookes.While.loop_unfold g body

/-- Least solution under inclusion of complete open traces. -/
theorem loop_least {k : Command Store}
    (h : branch g (Command.seq body k) Command.skip ≤ k) : loop g body ≤ k :=
  Proofs.Semantics.Brookes.While.loop_least h

/-- Zero or more contiguous true rounds followed by a completed false guard. -/
theorem loop_completes_iff :
    (loop g body).completes s t () ↔
      ∃ r, Relation.ReflTransGen (continues g body) s r ∧ g.completes r t false :=
  Proofs.Semantics.Brookes.While.loop_completes_iff

/-- In isolation the predicate cannot change during polling. -/
theorem loop_test_skip_completes_iff {p : Store → Bool} :
    (loop (test p) Command.skip).completes s t () ↔ t = s ∧ p s = false :=
  Proofs.Semantics.Brookes.While.loop_test_skip_completes_iff

/-- A peer can run between the test and the selected arm. -/
theorem guard_interference {p : Store → Bool} {yes no peer : Command Store} {m : Store}
    (sample : p s = true) (other : peer.completes s m ()) (arm : yes.completes m t ()) :
    (Command.parallel (branch (test p) yes no) peer).completes s t () :=
  Proofs.Semantics.Brookes.While.guard_interference sample other arm

/-- A guard reads zero, a peer writes one, then the selected arm writes two.
Neither serial order has this final byte. -/
theorem byte_interference :
    let write := fun v : UInt8 => effect (fun _ t => t = v)
    let check := branch (test fun x => x == 0) (write 2) Command.skip
    (Command.parallel check (write 1)).completes 0 2 () ∧
      ¬(Command.seq check (write 1)).completes 0 2 () ∧
      ¬(Command.seq (write 1) check).completes 0 2 () :=
  Proofs.Semantics.Brookes.While.byte_interference

/-- Finite projection agrees on all open words. -/
theorem poll_completed (p : Store → Bool) :
    (poll p).completed none = loop (test p) Command.skip :=
  Proofs.Semantics.Brookes.While.poll_completed p

/-- From a true store there is a coherent infinite run with visible polls. -/
theorem poll_productive {p : Store → Bool} (h : p s = true) :
    ∃ run : (poll p).InfiniteRun none s, run.Productive :=
  Proofs.Semantics.Brookes.While.poll_productive h

end Silmaril.Semantics.Brookes.While
