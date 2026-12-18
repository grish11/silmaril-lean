module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KRet.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KMergeA

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KMergeA
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

theorem mergeStepOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (Y Z : Type u)
    [Nominal 𝔸 Y] [Nominal 𝔸 Z] : MergeStepOk M sem Y Z :=
  proof_mergeStepOk M sem Y Z

end

end SSA.V76b54c82.SC.Pool
