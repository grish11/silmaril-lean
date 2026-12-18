module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackLem.Thms
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackHeap.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackHeap

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyBackHeap
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (BackPool LzSt bdPerm)
open _root_.SSA.V35c1ddb8.SC.Pool (BackTbl LIx Proph RIx)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V6807f849.SC.Pool.LIx (toR)
open _root_.SSA.V6807f849.SC.Pool.RIx (toL)
open _root_.SSA.Ve2a996fe.SC.Pool (BackInv)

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

theorem heap_src {Q : Type u} [MulAction (FinPerm 𝔸) Q] {gh : BkGh 𝔸} {D U : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)} {σ' : Cfg 𝔸 S W Fml Y}
    {x' : LibSt 𝔸 S W Fml Y Q} {ρ : FinPerm 𝔸} {gL gE g₀ gx : Part 𝔸 W Fml}
    (hTbl : BackTbl ρ gh.Pc σ x σ') (hLib : BackLib dz U gh.Pc D σ x.env gE x')
    (hInv : BackInv sem own G gh D σ x gL gE) (hout : σ.out = FMap.empty)
    (hlk : ∀ ℓ, (ρ • x.pool).lk.val ℓ = (x.pool.lk.val ℓ).map (ρ • ·))
    (hth : ∀ a, (ρ • x.pool).th.val a = (x.pool.th.val a).map (ρ • ·))
    {T : Finset (RIx 𝔸)} {Fr : RIx 𝔸 → W}
    (mem_lib : ∀ k, k ≠ .rest → k ∈ x'.pool.slots → RIx.lib k ∈ T)
    (mem_tgt : ∀ k, k ≠ .env → k ≠ .rest → k ∈ σ'.slots → RIx.tgt k ∈ T)
    (mem_srest : RIx.srest ∈ T)
    (hFtgt : ∀ i, Fr (.tgt i) = (σ'.part gx i).1) (hFlib : ∀ i, Fr (.lib i) = (x'.pool.part gE i).1)
    (hFs : Fr .srest = σ.rest.1)
    (rl : 𝔸 → Prop) [DecidablePred rl]
    (hrl : ∀ ℓ, rl ℓ ↔ ∃ e0, x.pool.lk.val ℓ = some e0 ∧ (ℓ ∈ x.priv ∨ e0.2.isHeld = false))
    (k : Slot 𝔸) (hkenv : k ≠ .env) (hk : k ∈ σ.slots) :
    (σ.part g₀ k).1 = emp ∨ (toR gh.Pc x.priv σ.th.dom (.src k) ∈ T ∧
      toL gh.Pc x.priv x.env.pool.pool.dom x.pool.th.dom σ.th.dom rl
        (toR gh.Pc x.priv σ.th.dom (.src k)) = .src k ∧
      Fr (toR gh.Pc x.priv σ.th.dom (.src k)) = (σ.part g₀ k).1) :=
  proof_heap_src hTbl hLib hInv hout hlk hth mem_lib mem_tgt mem_srest hFtgt hFlib hFs rl hrl k hkenv hk

theorem heap_old {Q : Type u} [MulAction (FinPerm 𝔸) Q] {gh : BkGh 𝔸} {D U : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)}
    {x' : LibSt 𝔸 S W Fml Y Q} {gL gE : Part 𝔸 W Fml}
    (hLib : BackLib dz U gh.Pc D σ x.env gE x')
    (hInv : BackInv sem own G gh D σ x gL gE)
    {T : Finset (RIx 𝔸)} {Fr : RIx 𝔸 → W}
    (mem_lib : ∀ k, k ≠ .rest → k ∈ x'.pool.slots → RIx.lib k ∈ T)
    (mem_orest : RIx.orest ∈ T)
    (hFlib : ∀ i, Fr (.lib i) = (x'.pool.part gE i).1) (hFo : Fr .orest = x.env.pool.rest.1)
    (rl : 𝔸 → Prop) [DecidablePred rl]
    (k : Slot 𝔸) (hk : k ∈ x.env.pool.slots) :
    (x.env.pool.part gE k).1 = emp ∨ (toR gh.Pc x.priv σ.th.dom (.old k) ∈ T ∧
      toL gh.Pc x.priv x.env.pool.pool.dom x.pool.th.dom σ.th.dom rl
        (toR gh.Pc x.priv σ.th.dom (.old k)) = .old k ∧
      Fr (toR gh.Pc x.priv σ.th.dom (.old k)) = (x.env.pool.part gE k).1) :=
  proof_heap_old hLib hInv mem_lib mem_orest hFlib hFo rl k hk

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem heap_cover_lib {Q : Type u} [MulAction (FinPerm 𝔸) Q] {gh : BkGh 𝔸} {D U : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)}
    {x' : LibSt 𝔸 S W Fml Y Q} {gE g₀ : Part 𝔸 W Fml}
    (hLib : BackLib dz U gh.Pc D σ x.env gE x')
    {Sl : Finset (LIx 𝔸)} {Fl : LIx 𝔸 → W}
    (mem_src : ∀ k, k ≠ .env → k ∈ σ.slots → LIx.src k ∈ Sl)
    (mem_old : ∀ k ∈ x.env.pool.slots, LIx.old k ∈ Sl)
    (hFsrc : ∀ i, Fl (.src i) = (σ.part g₀ i).1) (hFold : ∀ i, Fl (.old i) = (x.env.pool.part gE i).1)
    (rl : 𝔸 → Prop) [DecidablePred rl]
    (k : Slot 𝔸) (hkr : k ≠ .rest) (hk : k ∈ x'.pool.slots) :
    (x'.pool.part gE k).1 = emp ∨
      (toL gh.Pc x.priv x.env.pool.pool.dom x.pool.th.dom σ.th.dom rl (.lib k) ∈ Sl ∧
        toR gh.Pc x.priv σ.th.dom
          (toL gh.Pc x.priv x.env.pool.pool.dom x.pool.th.dom σ.th.dom rl (.lib k)) = .lib k ∧
        (x'.pool.part gE k).1 =
          Fl (toL gh.Pc x.priv x.env.pool.pool.dom x.pool.th.dom σ.th.dom rl (.lib k))) :=
  proof_heap_cover_lib hLib mem_src mem_old hFsrc hFold rl k hkr hk

theorem back_heap_eq {gh : BkGh 𝔸} {D U : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {σ' : Cfg 𝔸 S W Fml Y}
    {x' : LibSt 𝔸 S W Fml Y E.Q} {pre : List (𝔸 × 𝔸)}
    (hP : Proph pre x) (hPool : BackPool (bdPerm pre) σ x σ')
    (hTbl : BackTbl (bdPerm pre) gh.Pc σ x σ')
    (hLib : BackLib dz U gh.Pc D σ x.env (E.part x.env.env) x')
    (hInv : BackInv sem own G gh D σ x ((Env.liberal M sem E F).part x.env)
      (E.part x.env.env))
    (hout : σ.out = FMap.empty) {g₀ cc z' : Part 𝔸 W Fml}
    (hcc : BigJoin (σ.part g₀) (σ.slots.erase .env) cc)
    (hz' : BigJoin (σ'.part ((Env.liberal M sem E F).part x')) σ'.slots z') :
    Join cc.1 (bdPerm pre • x.prod.1) z'.1 :=
  proof_back_heap_eq hP hPool hTbl hLib hInv hout hcc hz'

end

end SSA.V76b54c82.SC.Pool
