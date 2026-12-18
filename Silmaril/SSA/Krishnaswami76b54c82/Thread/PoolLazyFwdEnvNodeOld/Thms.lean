module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvCut.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeOld.Defs
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrOutVA.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeOld

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvNodeOld
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LbThr LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt bdPerm)
open _root_.SSA.V79f482db.SC.Pool (CopyKept)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem fonCopyKeptL_of {Q : Type u} [MulAction (FinPerm 𝔸) Q] {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {x : LzSt 𝔸 S W Fml Y Q} {σr σr' : Cfg 𝔸 S W Fml Zr}
    (h : CopyKept θ pre x σr σr') (hfix : ∀ a ∈ x.priv, bdPerm pre a = a) :
    FonCopyKeptL θ pre x σr σr' :=
  proof_fonCopyKeptL_of h hfix

theorem FonCopyKeptL.carry {Q : Type u} [MulAction (FinPerm 𝔸) Q] {θ : FinPerm 𝔸}
    {pre pre' : List (𝔸 × 𝔸)} {x y : LzSt 𝔸 S W Fml Y Q} {σr σr' : Cfg 𝔸 S W Fml Zr}
    (h : FonCopyKeptL θ pre x σr σr') (hp : bdPerm pre' • y.pool = bdPerm pre • x.pool)
    (hv : y.priv = x.priv) : FonCopyKeptL θ pre' y σr σr' :=
  FonCopyKeptL.proof_carry h hp hv

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]

theorem fon_lbThr_B {o o' : LibSt 𝔸 S W Fml Y E.Q} {B N : Finset 𝔸} {lab : SSA.Pool.Lbl 𝔸 W Fml}
    (h : LbThr M sem E o B N (.node lab) o') : B = ∅ :=
  proof_fon_lbThr_B h

theorem fon_after_of {P : SSA.Pool.Lbl 𝔸 W Fml → Prop} {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (hBd : FwdBindOk M sem E own G Rs F τz d Jr)
    (hFlush : FwdFlushOk M sem E own G Rs F τz d Jr)
    (hNB : FonNBAt P M sem E own G Rs F τz d Jr) :
    FeoAfterAt (fun l₀ => ∃ lab, l₀ = .node lab ∧ P lab) M sem E own G Rs F τz d Jr :=
  proof_fon_after_of hBd hFlush hNB

end

end SSA.V76b54c82.SC.Pool
