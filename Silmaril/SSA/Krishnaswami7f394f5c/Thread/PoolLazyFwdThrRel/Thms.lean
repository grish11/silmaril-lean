module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdThrRel.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdThrRelB.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdThrRel

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdThrRel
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

theorem fwdThrReleaseOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop)
    (hCD : FtrCopyDirtyOk M sem E own G Rs F τz d Jr)
    (hOut : FtrOutOk M sem E own G Rs F τz d Jr)
    (hFl : FtrFlushOk M sem E own G Rs F τz d Jr)
    (hPT : FtrPrivTkOk M sem E own G Rs F τz d Jr) :
    FwdThrReleaseOk M sem E own G Rs F τz d Jr :=
  proof_fwdThrReleaseOk E own G Rs F τz d Jr hCD hOut hFl hPT

end

end SSA.V7f394f5c.SC.Pool
