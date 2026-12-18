module

public import Silmaril.SSA.Krishnaswami.EEC.Sem.Thms
public import Silmaril.SSA.Krishnaswami.Model.HeapMachine.Defs
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyBack.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackRun

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyBackRun
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt SafeActs lzOf)
open _root_.SSA.V35c1ddb8.SC.Pool (PrAt)
open _root_.SSA.V4648594c.SC.Pool (BkGh bkSys)
open _root_.SSA.Ve2a996fe.SC.Pool (BackInvAt Env.lazyOf ShownAt)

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

omit [Nominal 𝔸 Z] in
theorem LzBackT.env_eq {gh : BkGh 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {g : Part 𝔸 W Fml} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (h : LzBackT M sem E F dz bs gh D σ g x D' σ' x') : x'.env = x.env.env :=
  LzBackT.proof_env_eq h

theorem back_inf_of (hS : BackStepOk M sem E dz own G Rs (fun _ => False) bs)
    (hM : BackMoveOk M sem E dz own G Rs (fun _ => False) bs)
    {f : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs fun _ => False).Q) × BkGh 𝔸}
    (htr : ∀ i, (bkSys M sem (Env.lazyOf M sem E G Rs fun _ => False)).tr (f i) (f (i + 1)))
    (hmk : ∀ i, ∃ j, i ≤ j ∧
      (bkSys M sem (Env.lazyOf M sem E G Rs fun _ => False)).move (f j) true (f (j + 1)))
    (hout : ∀ i, (f i).1.2.1.out = FMap.empty) (hsafe : ∀ i, SafeActs M (f i).1.2.1)
    (hpr : ∀ i, PrAt bs (lzOf (f i).1.2.2))
    (hK : ∀ i, Known (Env.lazyOf M sem E G Rs fun _ => False) (f i).1.1 (f i).1.2.1 (f i).1.2.2)
    (hsh : ∀ i, ShownAt M sem E G Rs (fun _ => False) (f i).1.2.2)
    (hInv : ∀ i, BackInvAt M sem E own G Rs (fun _ => False) (f i))
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (h0 : LzBackT M sem E (fun _ => False) dz bs (f 0).2 (f 0).1.1 (f 0).1.2.1
      ((Env.lazyOf M sem E G Rs fun _ => False).part (f 0).1.2.2) (lzOf (f 0).1.2.2) D' σ' x') :
    (sys M sem (Env.liberal M sem E fun _ => False)).Inf (D', σ', x') :=
  proof_back_inf_of hS hM htr hmk hout hsafe hpr hK hsh hInv h0

theorem back_live_of (hS : BackStepOk M sem E dz own G Rs F bs)
    (hM : BackMoveOk M sem E dz own G Rs F bs)
    {f : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) × BkGh 𝔸}
    (htr : ∀ i, (bkSys M sem (Env.lazyOf M sem E G Rs F)).tr (f i) (f (i + 1)))
    (hlv : ∀ i, ∃ j, i ≤ j ∧ ((bkSys M sem (Env.lazyOf M sem E G Rs F)).step (f j) (f (j + 1)) ∨
      (bkSys M sem (Env.lazyOf M sem E G Rs F)).move (f j) true (f (j + 1))))
    (hF : ∀ i, F (lzOf (f i).1.2.2).env.env)
    (hout : ∀ i, (f i).1.2.1.out = FMap.empty) (hsafe : ∀ i, SafeActs M (f i).1.2.1)
    (hpr : ∀ i, PrAt bs (lzOf (f i).1.2.2))
    (hK : ∀ i, Known (Env.lazyOf M sem E G Rs F) (f i).1.1 (f i).1.2.1 (f i).1.2.2)
    (hsh : ∀ i, ShownAt M sem E G Rs F (f i).1.2.2)
    (hInv : ∀ i, BackInvAt M sem E own G Rs F (f i))
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (h0 : LzBackT M sem E F dz bs (f 0).2 (f 0).1.1 (f 0).1.2.1
      ((Env.lazyOf M sem E G Rs F).part (f 0).1.2.2) (lzOf (f 0).1.2.2) D' σ' x') :
    (SSA.V6807f849.Sys.live (sys M sem (Env.liberal M sem E F))).Inf (D', σ', x') :=
  proof_back_live_of hS hM htr hlv hF hout hsafe hpr hK hsh hInv h0

end

end SSA.V76b54c82.SC.Pool
