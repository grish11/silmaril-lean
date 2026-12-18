module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeOld.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeOldA.Defs
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeOldA

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvNodeOldA
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LbThr LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (BackPool LzSt)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem fon_new_made (l : SSA.Pool.Lbl 𝔸 W Fml) : l.new ⊆ l.made :=
  proof_fon_new_made l

theorem fon_given_names (l : SSA.Pool.Lbl 𝔸 W Fml) : l.given ⊆ l.names :=
  proof_fon_given_names l

theorem fon_lbThr_N {o o' : LibSt 𝔸 S W Fml Y E.Q} {B N : Finset 𝔸} {lab : SSA.Pool.Lbl 𝔸 W Fml}
    (h : LbThr M sem E o B N (.node lab) o') : N ⊆ lab.given :=
  proof_fon_lbThr_N h

theorem BackPool.retbl {Q : Type u} [MulAction (FinPerm 𝔸) Q] {ρ : FinPerm 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y Q} {σ' : Cfg 𝔸 S W Fml Y}
    (h : BackPool ρ σ x σ') (hth : x.pool.th.dom ⊆ x.priv) : BackPool ρ σ₁ x σ' :=
  BackPool.proof_retbl h hth

theorem fonNBAt_of {P : SSA.Pool.Lbl 𝔸 W Fml → Prop} {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (hL : FonLblOk P M sem E own G Rs F τz d Jr) :
    FonNBAt P M sem E own G Rs F τz d Jr :=
  proof_fonNBAt_of hL

end

end SSA.V76b54c82.SC.Pool
