module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnv.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvERest.Defs
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvERestC.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdTok.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvERest

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvERest
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem fwdEnvERestOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop)
    (hQ : FeeAfterQuietOk M sem E own G Rs F τz d Jr)
    (hN : FeeAfterNodeOk M sem E own G Rs F τz d Jr) :
    FwdEnvERestOk M sem E own G Rs F τz d Jr :=
  proof_fwdEnvERestOk E own G Rs F τz d Jr hQ hN

end

end SSA.V76b54c82.SC.Pool
