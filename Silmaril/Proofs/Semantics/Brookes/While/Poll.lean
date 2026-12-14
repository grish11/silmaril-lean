module

public import Silmaril.Semantics.Brookes.While.Defs
public import Silmaril.Semantics.Brookes.Divergence.Thms

public section

namespace Silmaril.Proofs.Semantics.Brookes.While

open Silmaril.Semantics.Brookes Silmaril.Semantics.Brookes.While
open Silmaril.Semantics.Brookes.Divergence

universe u

variable {Store : Type u} {s : Store}

theorem poll_completed (p : Store → Bool) :
    (poll p).completed none = loop (test p) Command.skip := by
  rw [poll, Machine.completed_iterate, Round.completed_pure, Behavior.ret_bind]
  unfold loop
  apply congrArg (fun f => Behavior.iterate f ())
  funext x
  rw [Round.completed_map, Round.completed_atomic, Behavior.mapResult_eq_bind]
  unfold round branch test Command.skip
  rw [Behavior.ret_bind]
  apply congrArg (Behavior.bind _)
  funext b
  cases b <;> rfl

theorem poll_productive {p : Store → Bool} (h : p s = true) :
    ∃ run : (poll p).InfiniteRun none s, run.Productive := by
  let run : (poll p).InfiniteRun none s := {
    control := fun n => match n with
      | 0 => none
      | _ + 1 => some (.inr ())
    store := fun _ => s
    label := fun n => match n with
      | 0 => .silent
      | _ + 1 => .visible (s, s)
    starts := rfl
    initialStore := rfl
    steps := by
      intro n
      cases n
      · exact ⟨(), ⟨rfl, rfl⟩, rfl⟩
      · exact ⟨.inr (), ⟨true, ⟨rfl, h.symm⟩, rfl⟩, rfl⟩
    realizes := by intro n; cases n <;> rfl
  }
  exact ⟨run, fun n => ⟨n + 1, Nat.le_succ n, (s, s), rfl⟩⟩

end Silmaril.Proofs.Semantics.Brookes.While
