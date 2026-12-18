module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeE.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeEA.Defs
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeEA

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvNodeEA
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.Vc314fd3e.SC.Pool (RoundPool)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem fen_new_made (l : SSA.Pool.Lbl 𝔸 W Fml) : l.new ⊆ l.made :=
  proof_fen_new_made l

theorem fen_bsEnv_made {X : Type u} [Nominal 𝔸 X] {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]
    {G : Finset 𝔸} (hN : E.Named G) {x x' : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q}
    {B N : Finset 𝔸} {l : SSA.Pool.Lbl 𝔸 W Fml} {acc : Bool} (h : BsEnv sem E x B N (.node l) acc x') :
    l.made ⊆ B :=
  proof_fen_bsEnv_made hN h

theorem fen_given_smul {X : Type u} [Nominal 𝔸 X] (π : FinPerm 𝔸) (l : SSA.Pool.Lbl 𝔸 W Fml) :
    (π • (MvLbl.node l : MvLbl 𝔸 W Fml X)).given =
      (MvLbl.node l : MvLbl 𝔸 W Fml X).given.map π.toEmbedding :=
  proof_fen_given_smul π l

theorem RoundPool.withTbl {τz : Zr → Z} {σr : Cfg 𝔸 S W Fml Zr} {σ : Cfg 𝔸 S W Fml Z}
    (h : RoundPool τz σr σ) (T T' : Tbl 𝔸 W Fml) : RoundPool τz (σr.withTbl T) (σ.withTbl T') :=
  RoundPool.proof_withTbl h T T'

theorem feeNodeNBOk_of (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop)
    (hL : FeeNodeLblOk M sem E own G Rs F τz d Jr) :
    FeeNodeNBOk M sem E own G Rs F τz d Jr :=
  proof_feeNodeNBOk_of E own G Rs F τz d Jr hL

end

end SSA.V76b54c82.SC.Pool
