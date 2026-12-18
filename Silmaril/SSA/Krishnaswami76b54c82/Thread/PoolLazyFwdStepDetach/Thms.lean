module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdStepSkel.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdStepLem.Defs
public import Silmaril.SSA.Krishnaswami.EEC.Sem.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdStepSel.Thms
public import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdStepSel.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdStepDetach

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdStepDetach
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.V15c66f83.SC.Pool (TreeIsOp)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem fwdStep_detach (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FwdStepCase M sem E own G Rs F τz d Jr (TreeIsOp .detach) :=
  proof_fwdStep_detach E own G Rs F τz d Jr

end

end SSA.V76b54c82.SC.Pool
