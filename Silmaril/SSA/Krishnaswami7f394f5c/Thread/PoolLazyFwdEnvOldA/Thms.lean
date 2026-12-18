module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdEnv.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdTok.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdEnvOldA

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvOldA
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LbThr LibSt)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]

theorem feo_lbThr_names (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hI : M.NoInvent)
    {o o' : LibSt 𝔸 S W Fml X E.Q} {B N s : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    (h : LbThr M sem E o B N l o') (hfr : o'.free = o.free)
    (hs : Supports (↑s : Set 𝔸) o.pool) : l.names ⊆ s ∪ B ∪ l.given :=
  proof_feo_lbThr_names hW hM hI h hfr hs

theorem fmk_lbThr_names (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hI : M.NoInvent)
    {o o' : LibSt 𝔸 S W Fml X E.Q} {B N s : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    (h : LbThr M sem E o B N l o') (hs : Supports (↑s : Set 𝔸) o.pool) :
    l.names ⊆ s ∪ B ∪ (o.free \ o'.free) ∪ l.given :=
  proof_fmk_lbThr_names hW hM hI h hs

end

end SSA.V7f394f5c.SC.Pool
