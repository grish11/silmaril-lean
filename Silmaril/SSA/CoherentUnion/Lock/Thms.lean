module

public import Silmaril.SSA.CoherentUnion.Progress.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLawReleaseR.Thms
public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuckLaw.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDTotLaws.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnbridgeNode.Thms

import Silmaril.Proofs.SSA.CoherentUnion.Lock

/-! Independent Silmaril proofs for **Neel Krishnaswami**'s *ssa-v2*,
`notes/concurrent/total-runs.md` §4 (O1)(c) at
`95e9c8ce9ffb4a0ef2b90529e09df2e79f50fad2`.
See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Pool.CoherentUnion

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)} {lvl : F → ℕ}
  {D : Finset A} {p : Part A W F} {c : Tree (thrSigF A F S).R X}
  {m : WithTop ℕ} {O : Finset ℕ}

variable {Q : PostT A W F X} {ℓ : A} {R : F}

/-- Acquiring and releasing any unheld share protecting the empty part
restores the part and lockset when the level test passes. -/
theorem cycle_total {cl : LCell F} {x : X} (hh : cl.held = false)
    (empty : sem cl.fml = {emp}) (key : ℓ ∈ D)
    (hx : Supports (↑D : Set A) (Tree.ret x : Tree (thrSigF A F S).R X))
    (below : Below (lvl cl.fml) m O) (post : (x, cell W ℓ cl) ∈ Q O D) :
    M.SafeDTotRev True sem lvl Q (fun _ _ => ∅) D
      (acquireN ℓ (releaseN ℓ (Tree.ret x))) (cell W ℓ cl) m O :=
  Proofs.cycle_total hh empty key hx below post

/-- No upper tree for an immediate acquire at a half share can be
total with ceiling zero at the whole lock, regardless of its post. -/
theorem acquire_obstruction (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a)
    (he : M.Equivariant) (hi : M.NoInvent) (h0 : ∀ a w, M.step a w ≠ some ∅)
    (hs : ∀ (π : FinPerm A) φ r, r ∈ sem φ → π • r ∈ sem (π • φ))
    (prec : Precise sem R) {b : Tree (thrSigF A F S).R X}
    (le : LeRet M sem D (acquireN ℓ c) b (cell W ℓ (halfCell false R))) :
    ¬ M.SafeDTotRev True sem lvl Q (fun _ _ => ∅) D b (cell W ℓ (LCell.full false R)) 0 O :=
  Proofs.acquire_obstruction hw hm he hi h0 hs prec le

end SSA.Pool.CoherentUnion
