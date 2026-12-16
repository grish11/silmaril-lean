module

public import Silmaril.SSA.ExecGhost.Runs.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed5.Thms

/-!
# Blocking in the closed pool with resources

Neel Krishnaswami's P5 in *ssa-v2* compares exits and divergence.
These new Silmaril tests read the token pool's own tables and outbox.
See NOTICES/KrishnaswamiSSA.
-/

@[expose] public section

namespace SSA.ExecGhost

open Nom

variable {𝔸 W X F : Type} {S : ActSig} [DecidableEq 𝔸]

/-- All pending returns and stops have deposited their resources. -/
def Settled (z : Pool.Cfg 𝔸 S W F X) : Prop :=
  ∀ a c p, z.pool.val a = some (c, p) → ¬ Ended (Tree.forget c)

/-- Enabledness on a settled pool. A child in the thread table and
still in the pool is running. Only acquire and join can wait. -/
def CanRun (z : Pool.Cfg 𝔸 S W F X) (t : Thread 𝔸 S X) : Prop :=
  (∀ (a : 𝔸) f, t = Tree.node ⟨.inr .acquire, a⟩ f →
    (z.lk.val a).map (fun e => e.2.st) ≠ some LockSt.held) ∧
  (∀ (a : 𝔸) f, t = Tree.node ⟨.inr .join, a⟩ f → ¬ (a ∈ z.th.dom ∧ a ∈ z.pool.dom))

variable [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 F] [Nominal 𝔸 X]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

/-- As in PoolStuck, one action with no outcome suffices. Otherwise
every thread must be disabled and the program must be unfinished. -/
def TokenStuck (M : Machine 𝔸 S W) (main : 𝔸) (z : Pool.Cfg 𝔸 S W F X) (w : W) : Prop :=
  Settled z ∧
    ((¬ (z.pool.dom = ∅ ∧ main ∈ z.out.dom) ∧
      ∀ a c p, z.pool.val a = some (c, p) → ¬ CanRun z (Tree.forget c)) ∨
    ∃ a c p k v f, z.pool.val a = some (c, p) ∧
      Tree.forget c = Tree.node ⟨.inl k, v⟩ f ∧ M.step ⟨k, v⟩ w = some ∅)

variable (M : Machine 𝔸 S W) (sem : F → Set (Part 𝔸 W F)) (g : Part 𝔸 W F)
  (D : Finset 𝔸) (z : Pool.Cfg 𝔸 S W F X)

/-- Projection of a run onto its return and final physical state. -/
def TokenExit (main : 𝔸) (o : Res 𝔸 (X × W)) : Prop :=
  ∃ B E z' x p w τ, Pool.RunG M sem g D z B E z' ∧ z'.pool.dom = ∅ ∧
    z'.out.val main = some (x, p) ∧ Pool.FitsAt sem z' g (w, τ) ∧ o = Res.mk B (x, w)

def TokenFault : Prop :=
  ∃ B E z', Pool.RunG M sem g D z B E z' ∧ Pool.Fault M sem z' g

def TokenBlock (main : 𝔸) : Prop :=
  ∃ B E z' w τ, Pool.RunG M sem g D z B E z' ∧ Pool.FitsAt sem z' g (w, τ) ∧
    TokenStuck M main z' w

end SSA.ExecGhost
