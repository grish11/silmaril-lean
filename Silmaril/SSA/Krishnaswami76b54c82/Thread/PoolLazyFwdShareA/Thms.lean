module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwd.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdShareA

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdShareA
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X X' : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

theorem shA_part_ne_env (σ : Cfg 𝔸 S W Fml X) (g g' : Part 𝔸 W Fml) {i : Slot 𝔸}
    (hi : i ≠ Slot.env) : σ.part g i = σ.part g' i :=
  proof_shA_part_ne_env σ g g' hi

theorem shA_smul [Nominal 𝔸 X] (π : FinPerm 𝔸) {σ : Cfg 𝔸 S W Fml X} {priv : Finset 𝔸}
    {g : Part 𝔸 W Fml} (g' : Part 𝔸 W Fml)
    (h : ∀ (ℓ : 𝔸) (R : Fml) (r : Part 𝔸 W Fml), σ.lk.val ℓ = some (R, .free r) → ℓ ∉ priv →
      ∃ i ∈ σ.slots, i ≠ Slot.env ∧ ((σ.part g i).2.2.1.val ℓ).isSome) :
    ∀ (ℓ : 𝔸) (R : Fml) (r : Part 𝔸 W Fml), (π • σ).lk.val ℓ = some (R, .free r) →
      ℓ ∉ priv.map π.toEmbedding →
      ∃ i ∈ (π • σ).slots, i ≠ Slot.env ∧ (((π • σ).part g' i).2.2.1.val ℓ).isSome :=
  proof_shA_smul π g' h

theorem shA_frame {σ : Cfg 𝔸 S W Fml X} {σ' : Cfg 𝔸 S W Fml X'} {priv priv' : Finset 𝔸}
    {g : Part 𝔸 W Fml} (g' : Part 𝔸 W Fml)
    (h : ∀ (ℓ : 𝔸) (R : Fml) (r : Part 𝔸 W Fml), σ.lk.val ℓ = some (R, .free r) → ℓ ∉ priv →
      ∃ i ∈ σ.slots, i ≠ Slot.env ∧ ((σ.part g i).2.2.1.val ℓ).isSome)
    (hlk : ∀ (ℓ : 𝔸) (R : Fml) (r : Part 𝔸 W Fml), σ'.lk.val ℓ = some (R, .free r) →
      ℓ ∉ priv' → ∃ (R₀ : Fml) (r₀ : Part 𝔸 W Fml), σ.lk.val ℓ = some (R₀, .free r₀) ∧ ℓ ∉ priv)
    (hsl : ∀ (ℓ : 𝔸) (R : Fml) (r : Part 𝔸 W Fml), σ'.lk.val ℓ = some (R, .free r) →
      ℓ ∉ priv' → ∀ i ∈ σ.slots, i ≠ Slot.env → ((σ.part g i).2.2.1.val ℓ).isSome →
      ∃ j ∈ σ'.slots, j ≠ Slot.env ∧ ((σ'.part g' j).2.2.1.val ℓ).isSome) :
    ∀ (ℓ : 𝔸) (R : Fml) (r : Part 𝔸 W Fml), σ'.lk.val ℓ = some (R, .free r) → ℓ ∉ priv' →
      ∃ j ∈ σ'.slots, j ≠ Slot.env ∧ ((σ'.part g' j).2.2.1.val ℓ).isSome :=
  proof_shA_frame g' h hlk hsl

theorem shA_setThr {σ : Cfg 𝔸 S W Fml X} {priv : Finset 𝔸} {g : Part 𝔸 W Fml} (g' : Part 𝔸 W Fml)
    {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : ∀ (ℓ : 𝔸) (R : Fml) (r : Part 𝔸 W Fml), σ.lk.val ℓ = some (R, .free r) → ℓ ∉ priv →
      ∃ i ∈ σ.slots, i ≠ Slot.env ∧ ((σ.part g i).2.2.1.val ℓ).isSome)
    (hp : ∀ ℓ : 𝔸, ((σ.part g (.thr t)).2.2.1.val ℓ).isSome → (p.2.2.1.val ℓ).isSome) :
    ∀ (ℓ : 𝔸) (R : Fml) (r : Part 𝔸 W Fml), (σ.setThr t c p).lk.val ℓ = some (R, .free r) →
      ℓ ∉ priv → ∃ i ∈ (σ.setThr t c p).slots, i ≠ Slot.env ∧
        (((σ.setThr t c p).part g' i).2.2.1.val ℓ).isSome :=
  proof_shA_setThr g' h hp

end

end SSA.V76b54c82.SC.Pool
