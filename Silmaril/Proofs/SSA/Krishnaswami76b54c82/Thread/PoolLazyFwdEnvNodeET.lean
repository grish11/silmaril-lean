module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeEC.Thms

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

theorem proof_fet_env_take {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g p₀ k z : Part 𝔸 W Fml}
    (h : BigJoin (σ.part g) σ.slots z) (hj : Join p₀ k g) :
    ∃ A : Part 𝔸 W Fml, Join A k z ∧ ∀ {r g' xg : Part 𝔸 W Fml}, Join p₀ r g' → Join A r xg →
      BigJoin (σ.part g') σ.slots xg := by
  obtain ⟨R, hR, hgR⟩ := Cfg.take_env h
  obtain ⟨A, hA1, hA2⟩ := join_xchg hj hgR
  refine ⟨A, hA2, fun {r g' xg} hr hx => ?_⟩
  obtain ⟨u, hu, hux⟩ := join_xchg hA1 hx
  obtain rfl := join_func hr hu
  exact BigJoin.of_take Cfg.env_mem_slots (Cfg.env_others hR) hux

end

end SSA.V76b54c82.SC.Pool
