module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdShareC.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdThrBaseA.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdThrForkA.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdThrRelB.Defs
public import Silmaril.SSA.KrishnaswamiForwardThreads.Thread.PoolLazyFwdThrRelB.Defs
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdThrRelB

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdThrRelB
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.V13afee2b.SC.Pool (ftrN ftrPart)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem ftr_own_ok (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FtrCaseOk M sem E own G Rs F τz d Jr fun θ pre x ℓ r =>
      ftrN θ pre ℓ ∈ x.priv ∨ (ftrN θ pre ℓ ∉ x.priv ∧ x.pool.lk.val (ftrN θ pre ℓ) = none ∧
        FtrDirty x (ftrN θ pre ℓ) (ftrPart θ pre r)) :=
  proof_ftr_own_ok E own G Rs F τz d Jr

end

end SSA.V7f394f5c.SC.Pool
