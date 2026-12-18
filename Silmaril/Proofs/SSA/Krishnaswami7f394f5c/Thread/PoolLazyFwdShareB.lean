module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwd.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdShareB
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

theorem proof_cpShare_env {σ : Cfg 𝔸 S W Fml X} {P : Finset 𝔸} {g g' : Part 𝔸 W Fml}
    (h : ShClause σ P g) : ShClause σ P g' := by
  obtain ⟨ρ, h⟩ := h
  refine ⟨ρ, fun ℓ R r hl hP => ?_⟩
  obtain ⟨i, hi, hne, hrk, hs⟩ := h ℓ R r hl hP
  refine ⟨i, hi, hne, hrk, ?_⟩
  cases i with
  | env => exact (hne rfl).elim
  | _ => exact hs

end

end SSA.V7f394f5c.SC.Pool
