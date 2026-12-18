module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackAct.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackBind.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackEnv.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackEnvE.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackInvEnv.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackInvStep.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackInvThr.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackMid.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackOwn.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackPub.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackRun.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackStepOut.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackStepOwn.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackStepStop.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackThrBase.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackThrNode.Thms
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackOk.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackOk

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyBackOk
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (SafeActs lzOf)
open _root_.SSA.V35c1ddb8.SC.Pool (PrAt)
open _root_.SSA.Ve2a996fe.SC.Pool (BackInvAt BackInvOk Env.lazyOf ShownAt)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {dz : Z → Tree (thrSigF 𝔸 Fml S).R Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

theorem backInvOk (H : BackHyp M sem E own G) : BackInvOk M sem E own G Rs F :=
  proof_backInvOk H

theorem backStepOk (H : BackHyp M sem E own G)
    (hdz : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z,
      dz (π • z) = π • dz z) : BackStepOk M sem E dz own G Rs F bs :=
  proof_backStepOk H hdz

theorem backMoveOk (H : BackHyp M sem E own G)
    (hdz : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z,
      dz (π • z) = π • dz z) : BackMoveOk M sem E dz own G Rs F bs :=
  proof_backMoveOk H hdz

theorem back_inf (H : BackHyp M sem E own G)
    (hdz : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z, dz (π • z) = π • dz z)
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs fun _ => False).Q}
    (hInf : (sys M sem (Env.lazyOf M sem E G Rs fun _ => False)).Inf u)
    (hout : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs fun _ => False)).Reach u v →
      v.2.1.out = FMap.empty)
    (hsafe : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs fun _ => False)).Reach u v →
      SafeActs M v.2.1)
    (hK : Known (Env.lazyOf M sem E G Rs fun _ => False) u.1 u.2.1 u.2.2)
    (hI : BackInvAt M sem E own G Rs (fun _ => False) (u, ⟨∅⟩)) :
    ∃ bs : List (𝔸 × 𝔸), PrAt bs (lzOf u.2.2) ∧
      ∀ (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q),
        LzBackT M sem E (fun _ => False) dz bs ⟨∅⟩ u.1 u.2.1
          ((Env.lazyOf M sem E G Rs fun _ => False).part u.2.2) (lzOf u.2.2) D' σ' x' →
        (sys M sem (Env.liberal M sem E fun _ => False)).Inf (D', σ', x') :=
  proof_back_inf H hdz hInf hout hsafe hK hI

theorem back_live (H : BackHyp M sem E own G)
    (hdz : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z, dz (π • z) = π • dz z)
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hF : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u v → F (lzOf v.2.2).env.env)
    (hL : (SSA.V6807f849.Sys.live (sys M sem (Env.lazyOf M sem E G Rs F))).Inf u)
    (hout : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u v → v.2.1.out = FMap.empty)
    (hsafe : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u v → SafeActs M v.2.1)
    (hsh : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u v → ShownAt M sem E G Rs F v.2.2)
    (hK : Known (Env.lazyOf M sem E G Rs F) u.1 u.2.1 u.2.2)
    (hI : BackInvAt M sem E own G Rs F (u, ⟨∅⟩)) :
    ∃ bs : List (𝔸 × 𝔸), PrAt bs (lzOf u.2.2) ∧
      ∀ (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q),
        LzBackT M sem E F dz bs ⟨∅⟩ u.1 u.2.1 ((Env.lazyOf M sem E G Rs F).part u.2.2) (lzOf u.2.2)
          D' σ' x' →
        (SSA.V6807f849.Sys.live (sys M sem (Env.liberal M sem E F))).Inf (D', σ', x') :=
  proof_back_live H hdz hF hL hout hsafe hsh hK hI

end

end SSA.V76b54c82.SC.Pool
