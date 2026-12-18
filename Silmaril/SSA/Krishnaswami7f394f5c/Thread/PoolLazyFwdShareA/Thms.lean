module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdShareA.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwd.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdShareA

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdShareA
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X X' : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

theorem ShClause.slot {σ : Cfg 𝔸 S W Fml X} {P : Finset 𝔸} {g : Part 𝔸 W Fml} (h : ShClause σ P g) :
    ∀ (ℓ : 𝔸) (R : Fml) (r : Part 𝔸 W Fml), σ.lk.val ℓ = some (R, .free r) → ℓ ∉ P →
      ∃ i ∈ σ.slots, i ≠ Slot.env ∧ ((σ.part g i).2.2.1.val ℓ).isSome :=
  ShClause.proof_slot h

theorem cpRk_of_notLock {σ : Cfg 𝔸 S W Fml X} {P : Finset 𝔸} {ρ : 𝔸 → ℕ} {ℓ : 𝔸} {i : Slot 𝔸}
    (h : ∀ (m : 𝔸) (R : Fml) (r : Part 𝔸 W Fml), i = Slot.lock m → σ.lk.val m = some (R, .free r) →
      m ∈ P) : CpRk σ P ρ ℓ i :=
  proof_cpRk_of_notLock h

theorem cpRk_of_ne {σ : Cfg 𝔸 S W Fml X} {P : Finset 𝔸} {ρ : 𝔸 → ℕ} {ℓ : 𝔸} {i : Slot 𝔸}
    (h : ∀ m : 𝔸, i ≠ Slot.lock m) : CpRk σ P ρ ℓ i :=
  proof_cpRk_of_ne h

theorem cpRk_mono {σ : Cfg 𝔸 S W Fml X} {σ' : Cfg 𝔸 S W Fml X'} {P P' : Finset 𝔸}
    {ρ : 𝔸 → ℕ} {ℓ : 𝔸} {i : Slot 𝔸} (h : CpRk σ P ρ ℓ i)
    (hlk : ∀ (m : 𝔸) (R : Fml) (r : Part 𝔸 W Fml), σ'.lk.val m = some (R, .free r) → m ∉ P' →
      ∃ (R₀ : Fml) (r₀ : Part 𝔸 W Fml), σ.lk.val m = some (R₀, .free r₀) ∧ m ∉ P) :
    CpRk σ' P' ρ ℓ i :=
  proof_cpRk_mono h hlk

theorem shA_smul [Nominal 𝔸 X] (π : FinPerm 𝔸) {σ : Cfg 𝔸 S W Fml X} {priv : Finset 𝔸}
    {g : Part 𝔸 W Fml} (g' : Part 𝔸 W Fml) (h : ShClause σ priv g) :
    ShClause (π • σ) (priv.map π.toEmbedding) g' :=
  proof_shA_smul π g' h

theorem shA_frameR {σ : Cfg 𝔸 S W Fml X} {σ' : Cfg 𝔸 S W Fml X'} {priv priv' : Finset 𝔸}
    {g : Part 𝔸 W Fml} (g' : Part 𝔸 W Fml) {ρ : 𝔸 → ℕ} (h : CpShR σ priv g ρ)
    (hlk : ∀ (ℓ : 𝔸) (R : Fml) (r : Part 𝔸 W Fml), σ'.lk.val ℓ = some (R, .free r) →
      ℓ ∉ priv' → ∃ (R₀ : Fml) (r₀ : Part 𝔸 W Fml), σ.lk.val ℓ = some (R₀, .free r₀) ∧ ℓ ∉ priv)
    (hsl : ∀ (ℓ : 𝔸) (R : Fml) (r : Part 𝔸 W Fml), σ'.lk.val ℓ = some (R, .free r) →
      ℓ ∉ priv' → ∀ i ∈ σ.slots, i ≠ Slot.env → CpRk σ priv ρ ℓ i →
      ((σ.part g i).2.2.1.val ℓ).isSome →
      ∃ j ∈ σ'.slots, j ≠ Slot.env ∧ (j = i ∨ ∀ (m : 𝔸) (R' : Fml) (r' : Part 𝔸 W Fml),
        j = Slot.lock m → σ'.lk.val m = some (R', .free r') → m ∈ priv') ∧
        ((σ'.part g' j).2.2.1.val ℓ).isSome) :
    CpShR σ' priv' g' ρ :=
  proof_shA_frameR g' h hlk hsl

theorem shA_frame {σ : Cfg 𝔸 S W Fml X} {σ' : Cfg 𝔸 S W Fml X'} {priv priv' : Finset 𝔸}
    {g : Part 𝔸 W Fml} (g' : Part 𝔸 W Fml) (h : ShClause σ priv g)
    (hlk : ∀ (ℓ : 𝔸) (R : Fml) (r : Part 𝔸 W Fml), σ'.lk.val ℓ = some (R, .free r) →
      ℓ ∉ priv' → ∃ (R₀ : Fml) (r₀ : Part 𝔸 W Fml), σ.lk.val ℓ = some (R₀, .free r₀) ∧ ℓ ∉ priv)
    (hsl : ∀ (ℓ : 𝔸) (R : Fml) (r : Part 𝔸 W Fml), σ'.lk.val ℓ = some (R, .free r) →
      ℓ ∉ priv' → ∀ i ∈ σ.slots, i ≠ Slot.env → ((σ.part g i).2.2.1.val ℓ).isSome →
      ∃ j ∈ σ'.slots, j ≠ Slot.env ∧ (j = i ∨ ∀ (m : 𝔸) (R' : Fml) (r' : Part 𝔸 W Fml),
        j = Slot.lock m → σ'.lk.val m = some (R', .free r') → m ∈ priv') ∧
        ((σ'.part g' j).2.2.1.val ℓ).isSome) :
    ShClause σ' priv' g' :=
  proof_shA_frame g' h hlk hsl

theorem shA_setThr {σ : Cfg 𝔸 S W Fml X} {priv : Finset 𝔸} {g : Part 𝔸 W Fml} (g' : Part 𝔸 W Fml)
    {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (h : ShClause σ priv g)
    (hp : ∀ ℓ : 𝔸, ((σ.part g (.thr t)).2.2.1.val ℓ).isSome → (p.2.2.1.val ℓ).isSome) :
    ShClause (σ.setThr t c p) priv g' :=
  proof_shA_setThr g' h hp

end

end SSA.V7f394f5c.SC.Pool
