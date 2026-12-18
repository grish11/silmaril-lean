module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyBack.Defs
public import Silmaril.SSA.KrishnaswamiForwardHeap.Thread.PoolLazyFwdHeapInvA.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvHeapEx

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvHeapEx
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (BackPool LzSt bdPerm)
open _root_.SSA.V35c1ddb8.SC.Pool (BackTbl Proph)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.Vc314fd3e.SC.Pool (LzSt.noFree RoundPool)
open _root_.SSA.Ve2a996fe.SC.Pool (BackInv)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem bigJoin_of_fst_snd {ι : Type*} [DecidableEq ι] {f : ι → Part 𝔸 W Fml} {s : Finset ι}
    {h : W} {t : Tok 𝔸 Fml} (h1 : BigJoin (fun i => (f i).1) s h)
    (h2 : BigJoin (fun i => (f i).2) s t) : BigJoin f s (h, t) :=
  proof_bigJoin_of_fst_snd h1 h2

theorem fwdHeapEx {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸} {F : E.Q → Prop} {τz : Zr → Z}
    (H : BackHyp M sem E own G) {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {D s : Finset 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {σa : Cfg 𝔸 S W Fml Zr}
    {σl : Cfg 𝔸 S W Fml Z} {ρa : Cfg 𝔸 S W Fml Y} {gL' ga' za zl : Part 𝔸 W Fml}
    (hP : Proph pre x) (hPool : BackPool (bdPerm pre) σl x ρa)
    (hTbl : BackTbl (bdPerm pre) ∅ σl x (ρa.withTbl σa.toTbl)) (hnil : ρa.toTbl = Tbl.nil)
    (hInv : BackInv (Q := E.Q) sem own G gh D σl (LzSt.noFree x) ((Env.liberal M sem E F).part x.env)
      (E.part x.env.env))
    (hR : RoundPool τz σa σl)
    (htok : gL'.2 = ((Env.liberal M sem E F).part x.env).2)
    (hs : Supports (↑s : Set 𝔸) gL') (hsfix : ∀ a ∈ s, bdPerm pre a = a)
    (hga : BigJoin (ρa.part gL') ρa.slots ga') (hfa : FitsAt sem σa ga' za)
    (hfl : FitsAt sem σl (shown x) zl) :
    ∃ p' : Part 𝔸 W Fml, BigJoin (x.pool.part gL') x.pool.slots p' ∧ p'.2 = x.prod.2 ∧
      ∃ zl' : Part 𝔸 W Fml, zl'.2 = zl.2 ∧ FitsAt sem σl (shown { x with prod := p' }) zl' :=
  proof_fwdHeapEx H hP hPool hTbl hnil hInv hR htok hs hsfix hga hfa hfl

end

end SSA.V76b54c82.SC.Pool
