module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyPreKeep.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvLem.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwd.Defs
public import Silmaril.SSA.Krishnaswami.EEC.Sem.Thms
public import Silmaril.SSA.KrishnaswamiForwardNames.Thread.PoolLazyFwdKey.Thms
public import Silmaril.SSA.KrishnaswamiFwdEnvRest.Thread.PoolLazyFwdEnvOldB.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvOldB

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvOldB
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LbThr LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem feo_start (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    {start : Prop}
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop)
    (H : FwdHyp M sem E own G Rs F τz d Jr) (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸))
    (gh : BkGh 𝔸) (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml Zr) (q q' : (Env.goOn M sem E F d).Q)
    (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml Zr) (l₀ : MvLbl 𝔸 W Fml Y) (z : Part 𝔸 W Fml)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) (acc : Bool)
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) l)
    (hfit : FitsAt sem σr q.2.1 z) (hl : LRel NoRes lb l₀)
    (hm : BsEnv sem (Env.liberal M sem E F) q B N l₀ acc q')
    (hq1 : q'.1 = q.1) (hlb : LbThr M sem E q.2.2 B N l₀ q'.2.2)
    (hacc : acc = true → F q.2.2.env)
    (hMv : Move sem σr q.2.1 lb σr' q'.2.1) (hF : Fits sem σr' q'.2.1)
    (hB : Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1))
    (hgv : Disjoint (θ • lb).given x.env.free)
    (hstart : q.1.pool = FMap.empty) (hfr : q'.2.2.free = q.2.2.free) :
    FwdMoveTo M sem E own G Rs F τz d θ pre start D acc (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l :=
  proof_feo_start E own G Rs F τz d Jr H θ pre gh x D σr σr' q q' B N lb l₀ z l acc hat hfit hl hm hq1 hlb hacc
    hMv hF hB hgv hstart hfr

end

end SSA.V76b54c82.SC.Pool
