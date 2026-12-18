module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeEC.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeET

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvNodeET
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]

theorem fet_env_take {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g p₀ k z : Part 𝔸 W Fml}
    (h : BigJoin (σ.part g) σ.slots z) (hj : Join p₀ k g) :
    ∃ A : Part 𝔸 W Fml, Join A k z ∧ ∀ {r g' xg : Part 𝔸 W Fml}, Join p₀ r g' → Join A r xg →
      BigJoin (σ.part g') σ.slots xg :=
  proof_fet_env_take h hj

end

end SSA.V76b54c82.SC.Pool
