module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeEB.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdEnvNodeEA.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdEnvNodeEB.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvNodeEB
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.V76b54c82.SC.Pool (Lbl.isAcquire Lbl.isDestroy Lbl.isDetach Lbl.isFork Lbl.isJoin
  Lbl.isNewlock Lbl.isRelease Lbl.isStop)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_feeNodeLblOk_of {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (h1 : FeeNodeLblAt Lbl.isFork M sem E own G Rs F τz d Jr)
    (h2 : FeeNodeLblAt Lbl.isStop M sem E own G Rs F τz d Jr)
    (h3 : FeeNodeLblAt Lbl.isJoin M sem E own G Rs F τz d Jr)
    (h4 : FeeNodeLblAt Lbl.isDetach M sem E own G Rs F τz d Jr)
    (h5 : FeeNodeLblAt Lbl.isNewlock M sem E own G Rs F τz d Jr)
    (h6 : FeeNodeLblAt Lbl.isAcquire M sem E own G Rs F τz d Jr)
    (h7 : FeeNodeLblAt Lbl.isRelease M sem E own G Rs F τz d Jr)
    (h8 : FeeNodeLblAt Lbl.isDestroy M sem E own G Rs F τz d Jr) :
    FeeNodeLblOk M sem E own G Rs F τz d Jr := by
  intro H θ θ' pre gh x D σr σr' q q' B N lab z Dl σl acc
  cases lab with
  | fork a Q => exact h1 H θ θ' pre gh x D σr σr' q q' B N _ z Dl σl acc trivial
  | stop a p => exact h2 H θ θ' pre gh x D σr σr' q q' B N _ z Dl σl acc trivial
  | join a p => exact h3 H θ θ' pre gh x D σr σr' q q' B N _ z Dl σl acc trivial
  | detach a => exact h4 H θ θ' pre gh x D σr σr' q q' B N _ z Dl σl acc trivial
  | newlock ℓ R r => exact h5 H θ θ' pre gh x D σr σr' q q' B N _ z Dl σl acc trivial
  | acquire ℓ r => exact h6 H θ θ' pre gh x D σr σr' q q' B N _ z Dl σl acc trivial
  | release ℓ r => exact h7 H θ θ' pre gh x D σr σr' q q' B N _ z Dl σl acc trivial
  | destroy ℓ r => exact h8 H θ θ' pre gh x D σr σr' q q' B N _ z Dl σl acc trivial

theorem proof_feeAfterNodeOk_of_lbl (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop)
    (h1 : FeeNodeLblAt Lbl.isFork M sem E own G Rs F τz d Jr)
    (h2 : FeeNodeLblAt Lbl.isStop M sem E own G Rs F τz d Jr)
    (h3 : FeeNodeLblAt Lbl.isJoin M sem E own G Rs F τz d Jr)
    (h4 : FeeNodeLblAt Lbl.isDetach M sem E own G Rs F τz d Jr)
    (h5 : FeeNodeLblAt Lbl.isNewlock M sem E own G Rs F τz d Jr)
    (h6 : FeeNodeLblAt Lbl.isAcquire M sem E own G Rs F τz d Jr)
    (h7 : FeeNodeLblAt Lbl.isRelease M sem E own G Rs F τz d Jr)
    (h8 : FeeNodeLblAt Lbl.isDestroy M sem E own G Rs F τz d Jr) :
    FeeAfterNodeOk M sem E own G Rs F τz d Jr :=
  feeAfterNodeOk_of E own G Rs F τz d Jr
    (feeNodeNBOk_of E own G Rs F τz d Jr (proof_feeNodeLblOk_of h1 h2 h3 h4 h5 h6 h7 h8))

end

end SSA.V7f394f5c.SC.Pool
