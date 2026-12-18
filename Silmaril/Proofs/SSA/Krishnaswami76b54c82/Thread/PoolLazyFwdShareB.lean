module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwd.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdShareB
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

theorem proof_cpShare_env {σ : Cfg 𝔸 S W Fml X} {P : Finset 𝔸} {g g' : Part 𝔸 W Fml}
    (h : ∀ (ℓ : 𝔸) (R : Fml) (r : Part 𝔸 W Fml), σ.lk.val ℓ = some (R, .free r) → ℓ ∉ P →
      ∃ i ∈ σ.slots, i ≠ Slot.env ∧ ((σ.part g i).2.2.1.val ℓ).isSome) :
    ∀ (ℓ : 𝔸) (R : Fml) (r : Part 𝔸 W Fml), σ.lk.val ℓ = some (R, .free r) → ℓ ∉ P →
      ∃ i ∈ σ.slots, i ≠ Slot.env ∧ ((σ.part g' i).2.2.1.val ℓ).isSome := by
  intro ℓ R r hl hP
  obtain ⟨i, hi, hne, hs⟩ := h ℓ R r hl hP
  refine ⟨i, hi, hne, ?_⟩
  cases i with
  | env => exact (hne rfl).elim
  | _ => exact hs

end

end SSA.V76b54c82.SC.Pool
