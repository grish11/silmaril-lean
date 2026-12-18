module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnv.Defs
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvQ.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnv

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnv
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt LzSt.start)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem FwdAtW.restOut_none {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) (hx : x.pool.out = FMap.empty)
    (s : 𝔸) : r.2.2.1.out.val s = none :=
  FwdAtW.proof_restOut_none hat hx s

theorem fwdEnvTake_empty {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr : Cfg 𝔸 S W Fml Zr} {q q' : (Env.goOn M sem E F d).Q}
    {B N : Finset 𝔸} {l₀ : MvLbl 𝔸 W Fml Y} {acc : Bool}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σr, q) l)
    (hx : x.pool.out = FMap.empty)
    (hm : BsEnv sem (Env.liberal M sem E F) q B N l₀ acc q') (hq : q'.1 ≠ q.1) : False :=
  proof_fwdEnvTake_empty hat hx hm hq

theorem fwdEnvTake_start {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr : Cfg 𝔸 S W Fml Zr} {q q' : (Env.goOn M sem E F d).Q}
    {B N : Finset 𝔸} {l₀ : MvLbl 𝔸 W Fml Y} {acc : Bool}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σr, q) l)
    (hs : ∃ (g : Part 𝔸 W Fml) (sn : Finset 𝔸), x = LzSt.start S Y g x.env sn)
    (hm : BsEnv sem (Env.liberal M sem E F) q B N l₀ acc q') (hq : q'.1 ≠ q.1) : False :=
  proof_fwdEnvTake_start hat hs hm hq

theorem fwdEnvTake {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr : Cfg 𝔸 S W Fml Zr} {q q' : (Env.goOn M sem E F d).Q}
    {B N : Finset 𝔸} {l₀ : MvLbl 𝔸 W Fml Y} {acc : Bool}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σr, q) l)
    (hm : BsEnv sem (Env.liberal M sem E F) q B N l₀ acc q') (hq : q'.1 ≠ q.1) : False :=
  proof_fwdEnvTake hat hm hq

theorem fwdEnvEOk_of (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop)
    (hR : FwdEnvERestOk M sem E own G Rs F τz d Jr) :
    FwdEnvEOk M sem E own G Rs F τz d Jr :=
  proof_fwdEnvEOk_of E own G Rs F τz d Jr hR

theorem fwdMoveEnvOk_of (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop)
    (hO : FwdEnvOldOk M sem E own G Rs F τz d Jr)
    (hE : FwdEnvERestOk M sem E own G Rs F τz d Jr) :
    FwdMoveEnvOk M sem E own G Rs F τz d Jr :=
  proof_fwdMoveEnvOk_of E own G Rs F τz d Jr hO hE

end

end SSA.V76b54c82.SC.Pool
