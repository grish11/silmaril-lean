module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwd.Thms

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

theorem proof_shA_part_ne_env {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)]
    (σ : Cfg 𝔸 S W Fml X) (g g' : Part 𝔸 W Fml) {i : Slot 𝔸}
    (hi : i ≠ Slot.env) : σ.part g i = σ.part g' i := by
  cases i with
  | env => exact absurd rfl hi
  | _ => rfl

theorem proof_shA_smul [Nominal 𝔸 X] (π : FinPerm 𝔸) {σ : Cfg 𝔸 S W Fml X} {priv : Finset 𝔸}
    {g : Part 𝔸 W Fml} (g' : Part 𝔸 W Fml)
    (h : ∀ (ℓ : 𝔸) (R : Fml) (r : Part 𝔸 W Fml), σ.lk.val ℓ = some (R, .free r) → ℓ ∉ priv →
      ∃ i ∈ σ.slots, i ≠ Slot.env ∧ ((σ.part g i).2.2.1.val ℓ).isSome) :
    ∀ (ℓ : 𝔸) (R : Fml) (r : Part 𝔸 W Fml), (π • σ).lk.val ℓ = some (R, .free r) →
      ℓ ∉ priv.map π.toEmbedding →
      ∃ i ∈ (π • σ).slots, i ≠ Slot.env ∧ (((π • σ).part g' i).2.2.1.val ℓ).isSome := by
  intro ℓ R r hl hp
  have hl' : ((σ.lk.val (π⁻¹ ℓ)).map fun b => π • b) = some (R, .free r) := hl
  obtain ⟨⟨R₀, e₀⟩, h0, he⟩ := Option.map_eq_some_iff.1 hl'
  cases e₀ with
  | held => simp [Prod.smul_mk] at he
  | free r₀ =>
    have hp' : π⁻¹ ℓ ∉ priv := fun hm => hp (by rw [FinPerm.mem_map]; exact hm)
    obtain ⟨i, hi, hne, hc⟩ := h _ _ _ h0 hp'
    have hne' : π • i ≠ Slot.env := by cases i <;> simp_all
    refine ⟨π • i, Cfg.mem_slots_smul.2 hi, hne', ?_⟩
    rw [proof_shA_part_ne_env _ g' (π • g) hne', Cfg.part_smul]
    show ((π • (σ.part g i).2.2.1).val ℓ).isSome
    rw [FMap.smul_val]
    simpa using hc

theorem proof_shA_frame {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {X' : Type u}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    {σ : Cfg 𝔸 S W Fml X} {σ' : Cfg 𝔸 S W Fml X'} {priv priv' : Finset 𝔸}
    {g : Part 𝔸 W Fml} (g' : Part 𝔸 W Fml)
    (h : ∀ (ℓ : 𝔸) (R : Fml) (r : Part 𝔸 W Fml), σ.lk.val ℓ = some (R, .free r) → ℓ ∉ priv →
      ∃ i ∈ σ.slots, i ≠ Slot.env ∧ ((σ.part g i).2.2.1.val ℓ).isSome)
    (hlk : ∀ (ℓ : 𝔸) (R : Fml) (r : Part 𝔸 W Fml), σ'.lk.val ℓ = some (R, .free r) →
      ℓ ∉ priv' → ∃ (R₀ : Fml) (r₀ : Part 𝔸 W Fml), σ.lk.val ℓ = some (R₀, .free r₀) ∧ ℓ ∉ priv)
    (hsl : ∀ (ℓ : 𝔸) (R : Fml) (r : Part 𝔸 W Fml), σ'.lk.val ℓ = some (R, .free r) →
      ℓ ∉ priv' → ∀ i ∈ σ.slots, i ≠ Slot.env → ((σ.part g i).2.2.1.val ℓ).isSome →
      ∃ j ∈ σ'.slots, j ≠ Slot.env ∧ ((σ'.part g' j).2.2.1.val ℓ).isSome) :
    ∀ (ℓ : 𝔸) (R : Fml) (r : Part 𝔸 W Fml), σ'.lk.val ℓ = some (R, .free r) → ℓ ∉ priv' →
      ∃ j ∈ σ'.slots, j ≠ Slot.env ∧ ((σ'.part g' j).2.2.1.val ℓ).isSome := by
  intro ℓ R r hl hp
  obtain ⟨R₀, r₀, h0, hp0⟩ := hlk ℓ R r hl hp
  obtain ⟨i, hi, hne, hc⟩ := h ℓ R₀ r₀ h0 hp0
  exact hsl ℓ R r hl hp i hi hne hc

theorem proof_shA_setThr {σ : Cfg 𝔸 S W Fml X} {priv : Finset 𝔸} {g : Part 𝔸 W Fml} (g' : Part 𝔸 W Fml)
    {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : ∀ (ℓ : 𝔸) (R : Fml) (r : Part 𝔸 W Fml), σ.lk.val ℓ = some (R, .free r) → ℓ ∉ priv →
      ∃ i ∈ σ.slots, i ≠ Slot.env ∧ ((σ.part g i).2.2.1.val ℓ).isSome)
    (hp : ∀ ℓ : 𝔸, ((σ.part g (.thr t)).2.2.1.val ℓ).isSome → (p.2.2.1.val ℓ).isSome) :
    ∀ (ℓ : 𝔸) (R : Fml) (r : Part 𝔸 W Fml), (σ.setThr t c p).lk.val ℓ = some (R, .free r) →
      ℓ ∉ priv → ∃ i ∈ (σ.setThr t c p).slots, i ≠ Slot.env ∧
        (((σ.setThr t c p).part g' i).2.2.1.val ℓ).isSome := by
  refine proof_shA_frame g' h (fun ℓ R r hl hp' => ⟨R, r, hl, hp'⟩) ?_
  intro ℓ R r _ _ i hi hne hc
  rw [Cfg.slots_setThr]
  by_cases hit : i = .thr t
  · subst hit
    refine ⟨.thr t, Finset.mem_insert_self _ _, hne, ?_⟩
    rw [proof_shA_part_ne_env _ g' g hne, Cfg.part_setThr, Function.update_self]
    exact hp ℓ hc
  · refine ⟨i, Finset.mem_insert_of_mem hi, hne, ?_⟩
    rw [proof_shA_part_ne_env _ g' g hne, Cfg.part_setThr, Function.update_of_ne hit]
    exact hc

end

end SSA.V76b54c82.SC.Pool
