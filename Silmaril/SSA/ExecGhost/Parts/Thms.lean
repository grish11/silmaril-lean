module

public import Silmaril.SSA.ExecGhost.Parts.Defs
import Silmaril.Proofs.SSA.ExecGhost.Parts

/-! # Tables, finalizers and blocking for Krishnaswami's P5 correspondence -/

public section

namespace SSA.ExecGhost

open Nom Machine Pool

variable {𝔸 W X F : Type} {S : ActSig} [DecidableEq 𝔸]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {D E B : Finset 𝔸} {σ σ' : St 𝔸 S X} {w w' : W} {m : 𝔸} {z z' : Cfg 𝔸 S W F X}

variable [Infinite 𝔸] [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W}

theorem stuck_iff (h : Corr m D σ z) (hz : Settled z) :
    M.PoolStuck σ w ↔ TokenStuck M m z w :=
  Proofs.stuck_iff h hz

variable [Nominal 𝔸 F] {sem : F → Set (Part 𝔸 W F)} {g : Part 𝔸 W F}

/-- Settle even a partially finished pool. Each return or stop removes
one thread and takes no physical step. -/
theorem settle (h : Pool.Rel M sem m g D σ w z) :
    ∃ E z', RunG M sem g D z ∅ E z' ∧ Pool.Rel M sem m g E σ w z' ∧ Settled z' :=
  Proofs.settle h

/-- Projection of any finite token run, including an unfinished one. -/
theorem forget_path (h : Pool.Rel M sem m g D σ w z) (hr : RunG M sem g D z B E z') :
    ∃ σ' w', M.PoolReaches σ w σ' w' ∧ Pool.Rel M sem m g E σ' w' z' :=
  Proofs.forget_path h hr

/-- Lift a finite scheduler path. Fresh names must also avoid the
resource pool's knowledge, which may include names in formulas. -/
theorem restore_path (hE : M.Equivariant) (h : Pool.Rel M sem m g D σ w z)
    (hr : M.PoolReaches σ w σ' w') :
    ∃ π : FinPerm 𝔸, ∃ B E z', RunG M sem g D z B E z' ∧
      Pool.Rel M sem m g E (π • σ') (π • w') z' :=
  Proofs.restore_path hE h hr

theorem no_token_fault (h : Pool.Rel M sem m g D σ w z) : ¬ TokenFault M sem g D z :=
  Proofs.no_token_fault h

/-- Resource and token erasure preserves both kinds of blocking. -/
theorem token_block_iff (hE : M.Equivariant) (h : Pool.Rel M sem m g D σ w z) :
    M.withSched.Blocked (run σ) w ↔ TokenBlock M sem g D z m :=
  Proofs.token_block_iff hE h

/-- Handles and fractional lock cells rule out all five failed table checks.
Model faults are impossible by goodness of the fitting token pool. -/
theorem no_scheduler_fault (hE : M.Equivariant) (h : Pool.Rel M sem m g D σ w z) :
    ¬ M.PoolFaults σ w :=
  Proofs.no_scheduler_fault hE h

end SSA.ExecGhost
