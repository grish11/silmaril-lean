module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdThr.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdThrLem.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdThr

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdThr
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem fwdMoveThrOk_of {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (hBase : FwdThrBaseOk M sem E own G Rs F τz d Jr)
    (hFork : FwdThrForkOk M sem E own G Rs F τz d Jr)
    (hNew : FwdThrNewlockOk M sem E own G Rs F τz d Jr)
    (hStop : FwdThrStopOk M sem E own G Rs F τz d Jr)
    (hJoin : FwdThrJoinOk M sem E own G Rs F τz d Jr)
    (hDet : FwdThrDetachOk M sem E own G Rs F τz d Jr)
    (hAcq : FwdThrAcquireOk M sem E own G Rs F τz d Jr)
    (hRel : FwdThrReleaseOk M sem E own G Rs F τz d Jr)
    (hDes : FwdThrDestroyOk M sem E own G Rs F τz d Jr) :
    FwdMoveThrOk M sem E own G Rs F τz d Jr :=
  proof_fwdMoveThrOk_of hBase hFork hNew hStop hJoin hDet hAcq hRel hDes

end

end SSA.V7f394f5c.SC.Pool
