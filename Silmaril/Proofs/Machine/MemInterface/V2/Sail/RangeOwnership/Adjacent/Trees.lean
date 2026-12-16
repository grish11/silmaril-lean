module

public import Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Adjacent.Defs

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Adjacent.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.Std _root_.SSA.Nom _root_.SSA.SepAlg
open scoped Pointwise ProdAlg
noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A]

abbrev T := SchedulerRA.Tree (Val Nat)

@[expose] def doneChild : T := SSA.Tree.node ⟨.inr .stop, .unit⟩ PEmpty.elim

@[expose] def worker (a : Nat) : T :=
  SSA.Tree.node ⟨.inl (.inl .write), (a, Val.num 1)⟩ (fun _ => doneChild)

@[expose] def readback (a : Nat) : T :=
  SSA.Tree.node ⟨.inl (.inl .read), a⟩ (fun v => SSA.Tree.ret v)

@[expose] def wait (a t : Nat) : T :=
  SSA.Tree.node ⟨.inr .join, t⟩ (fun _ => readback a)

@[expose] def parent (a t : Nat) : T :=
  SSA.Tree.node ⟨.inl (.inl .write), (a + 1, Val.num 2)⟩ (fun _ => wait a t)

@[expose] def forked (a : Nat) : T :=
  SSA.Tree.node ⟨.inr .fork, .unit⟩ (Sum.elim (parent a) (fun _ => worker a))

theorem erased (a : Nat) : SSA.Tree.forget (program.den (env a)) = forked a := by
  unfold program child forked
  simp only [InfiniteScheduler.den_op, CTm.den_fork, CTm.den_join, SSA.Tree.bind_node]
  erw [SSA.Tree.forget_node]
  refine congrArg (SSA.Tree.node _) ?_
  funext b
  cases b with
  | inl t =>
    simp only [Sum.elim_inl, parent]
    erw [SSA.Tree.forget_node, Std.val_pair, Std.val_numT, Std.val_var_s, Std.val_var_s, Std.val_var_z]
    refine congrArg (SSA.Tree.node _) ?_
    funext u
    unfold wait
    erw [SSA.Tree.forget_node, Std.val_var_s, Std.val_var_z]
    refine congrArg (SSA.Tree.node _) ?_
    funext z
    unfold readback
    erw [SSA.Tree.forget_node, Std.val_var_s, Std.val_var_s, Std.val_var_z]
    refine congrArg (SSA.Tree.node _) ?_
    funext v
    simp only [CTm.den, Model.val, Model.var]
    erw [SSA.Tree.forget_ret]
  | inr u =>
    simp only [Sum.elim_inr, worker]
    erw [SSA.Tree.forget_node, Std.val_pair, Std.val_numT, Std.val_var_z]
    refine congrArg (SSA.Tree.node _) ?_
    funext b
    simp only [CTm.den, SSA.Tree.stopT, doneChild]
    erw [SSA.Tree.ret_bind, SSA.Tree.thrOp_bind, SSA.Tree.forget_node]
    refine congrArg (SSA.Tree.node _) ?_
    funext z
    exact PEmpty.elim z

theorem atFork (a : Nat) : (source a).pool.tree Thr.main = some (forked a) := by
  have support := SSA.Tree.forget_supports (program.supports_den (env a))
  exact (St.tree_init_main ⟨_, support⟩).trans (congrArg some (erased a))

theorem static (a : Nat) : Static (MixedScheduler.site (source a)) := by
  apply static_init ⟨_, SSA.Tree.forget_supports (program.supports_den (env a))⟩
  rw [erased]
  apply SSA.Machine.Acts.node_intro (by constructor <;> intro e <;> cases e)
  intro r
  cases r <;> simp only [Sum.elim_inl, Sum.elim_inr]
  all_goals
    repeat'
      apply SSA.Machine.Acts.node_intro (by constructor <;> intro e <;> cases e)
      intro u
  · exact SSA.Machine.Acts.ret _ _
  · exact PEmpty.elim u

end
end Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Adjacent.Proofs
