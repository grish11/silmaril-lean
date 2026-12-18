module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdShareA.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwd.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdShareA
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.V76b54c82.SC.Pool (shA_part_ne_env)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X X' : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

theorem ShClause.proof_slot {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)]
    {σ : Cfg 𝔸 S W Fml X} {P : Finset 𝔸} {g : Part 𝔸 W Fml} (h : ShClause σ P g) :
    ∀ (ℓ : 𝔸) (R : Fml) (r : Part 𝔸 W Fml), σ.lk.val ℓ = some (R, .free r) → ℓ ∉ P →
      ∃ i ∈ σ.slots, i ≠ Slot.env ∧ ((σ.part g i).2.2.1.val ℓ).isSome := by
  obtain ⟨ρ, h⟩ := h
  intro ℓ R r hl hP
  obtain ⟨i, hi, hne, -, hc⟩ := h ℓ R r hl hP
  exact ⟨i, hi, hne, hc⟩

theorem proof_cpRk_of_notLock {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)]
    {σ : Cfg 𝔸 S W Fml X} {P : Finset 𝔸} {ρ : 𝔸 → ℕ} {ℓ : 𝔸} {i : Slot 𝔸}
    (h : ∀ (m : 𝔸) (R : Fml) (r : Part 𝔸 W Fml), i = Slot.lock m → σ.lk.val m = some (R, .free r) →
      m ∈ P) : CpRk σ P ρ ℓ i :=
  fun m R r hi hl hm => absurd (h m R r hi hl) hm

theorem proof_cpRk_of_ne {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)]
    {σ : Cfg 𝔸 S W Fml X} {P : Finset 𝔸} {ρ : 𝔸 → ℕ} {ℓ : 𝔸} {i : Slot 𝔸}
    (h : ∀ m : 𝔸, i ≠ Slot.lock m) : CpRk σ P ρ ℓ i :=
  fun m _ _ hi => absurd hi (h m)

theorem proof_cpRk_mono {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {X' : Type u}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    {σ : Cfg 𝔸 S W Fml X} {σ' : Cfg 𝔸 S W Fml X'} {P P' : Finset 𝔸}
    {ρ : 𝔸 → ℕ} {ℓ : 𝔸} {i : Slot 𝔸} (h : CpRk σ P ρ ℓ i)
    (hlk : ∀ (m : 𝔸) (R : Fml) (r : Part 𝔸 W Fml), σ'.lk.val m = some (R, .free r) → m ∉ P' →
      ∃ (R₀ : Fml) (r₀ : Part 𝔸 W Fml), σ.lk.val m = some (R₀, .free r₀) ∧ m ∉ P) :
    CpRk σ' P' ρ ℓ i := fun m R r hi hl hm => by
  obtain ⟨R₀, r₀, h0, hm0⟩ := hlk m R r hl hm
  exact h m R₀ r₀ hi h0 hm0

theorem proof_shA_smul [Nominal 𝔸 X] (π : FinPerm 𝔸) {σ : Cfg 𝔸 S W Fml X} {priv : Finset 𝔸}
    {g : Part 𝔸 W Fml} (g' : Part 𝔸 W Fml) (h : ShClause σ priv g) :
    ShClause (π • σ) (priv.map π.toEmbedding) g' := by
  obtain ⟨ρ, h⟩ := h
  have hfr : ∀ (ℓ : 𝔸) (R : Fml) (r : Part 𝔸 W Fml), (π • σ).lk.val ℓ = some (R, .free r) →
      ℓ ∉ priv.map π.toEmbedding →
      ∃ (R₀ : Fml) (r₀ : Part 𝔸 W Fml), σ.lk.val (π⁻¹ ℓ) = some (R₀, .free r₀) ∧
        π⁻¹ ℓ ∉ priv := by
    intro ℓ R r hl hp
    have hl' : ((σ.lk.val (π⁻¹ ℓ)).map fun b => π • b) = some (R, .free r) := hl
    obtain ⟨⟨R₀, e₀⟩, h0, he⟩ := Option.map_eq_some_iff.1 hl'
    cases e₀ with
    | held => simp [Prod.smul_mk] at he
    | free r₀ =>
      exact ⟨R₀, r₀, h0, fun hm => hp (by rw [FinPerm.mem_map]; exact hm)⟩
  refine ⟨fun a => ρ (π⁻¹ a), ?_⟩
  intro ℓ R r hl hp
  obtain ⟨R₀, r₀, h0, hp'⟩ := hfr ℓ R r hl hp
  obtain ⟨i, hi, hne, hrk, hc⟩ := h _ _ _ h0 hp'
  have hne' : π • i ≠ Slot.env := fun e => hne (by rw [← inv_smul_smul π i, e]; rfl)
  refine ⟨π • i, Cfg.mem_slots_smul.2 hi, hne', ?_, ?_⟩
  · intro m R' r' him hl' hm
    obtain ⟨R₁, r₁, h1, hm1⟩ := hfr m R' r' hl' hm
    have hi' : i = Slot.lock (π⁻¹ m) := by rw [← inv_smul_smul π i, him]; rfl
    exact hrk (π⁻¹ m) R₁ r₁ hi' h1 hm1
  · rw [shA_part_ne_env _ g' (π • g) hne', Cfg.part_smul]
    show ((π • (σ.part g i).2.2.1).val ℓ).isSome
    rw [FMap.smul_val]
    simpa using hc

theorem proof_shA_frameR {σ : Cfg 𝔸 S W Fml X} {σ' : Cfg 𝔸 S W Fml X'} {priv priv' : Finset 𝔸}
    {g : Part 𝔸 W Fml} (g' : Part 𝔸 W Fml) {ρ : 𝔸 → ℕ} (h : CpShR σ priv g ρ)
    (hlk : ∀ (ℓ : 𝔸) (R : Fml) (r : Part 𝔸 W Fml), σ'.lk.val ℓ = some (R, .free r) →
      ℓ ∉ priv' → ∃ (R₀ : Fml) (r₀ : Part 𝔸 W Fml), σ.lk.val ℓ = some (R₀, .free r₀) ∧ ℓ ∉ priv)
    (hsl : ∀ (ℓ : 𝔸) (R : Fml) (r : Part 𝔸 W Fml), σ'.lk.val ℓ = some (R, .free r) →
      ℓ ∉ priv' → ∀ i ∈ σ.slots, i ≠ Slot.env → CpRk σ priv ρ ℓ i →
      ((σ.part g i).2.2.1.val ℓ).isSome →
      ∃ j ∈ σ'.slots, j ≠ Slot.env ∧ (j = i ∨ ∀ (m : 𝔸) (R' : Fml) (r' : Part 𝔸 W Fml),
        j = Slot.lock m → σ'.lk.val m = some (R', .free r') → m ∈ priv') ∧
        ((σ'.part g' j).2.2.1.val ℓ).isSome) :
    CpShR σ' priv' g' ρ := by
  intro ℓ R r hl hp
  obtain ⟨R₀, r₀, h0, hp0⟩ := hlk ℓ R r hl hp
  obtain ⟨i, hi, hne, hrk, hc⟩ := h ℓ R₀ r₀ h0 hp0
  obtain ⟨j, hj, hjne, hji, hcj⟩ := hsl ℓ R r hl hp i hi hne hrk hc
  refine ⟨j, hj, hjne, ?_, hcj⟩
  rcases hji with rfl | hji
  · exact proof_cpRk_mono hrk hlk
  · exact proof_cpRk_of_notLock hji

theorem proof_shA_frame {σ : Cfg 𝔸 S W Fml X} {σ' : Cfg 𝔸 S W Fml X'} {priv priv' : Finset 𝔸}
    {g : Part 𝔸 W Fml} (g' : Part 𝔸 W Fml) (h : ShClause σ priv g)
    (hlk : ∀ (ℓ : 𝔸) (R : Fml) (r : Part 𝔸 W Fml), σ'.lk.val ℓ = some (R, .free r) →
      ℓ ∉ priv' → ∃ (R₀ : Fml) (r₀ : Part 𝔸 W Fml), σ.lk.val ℓ = some (R₀, .free r₀) ∧ ℓ ∉ priv)
    (hsl : ∀ (ℓ : 𝔸) (R : Fml) (r : Part 𝔸 W Fml), σ'.lk.val ℓ = some (R, .free r) →
      ℓ ∉ priv' → ∀ i ∈ σ.slots, i ≠ Slot.env → ((σ.part g i).2.2.1.val ℓ).isSome →
      ∃ j ∈ σ'.slots, j ≠ Slot.env ∧ (j = i ∨ ∀ (m : 𝔸) (R' : Fml) (r' : Part 𝔸 W Fml),
        j = Slot.lock m → σ'.lk.val m = some (R', .free r') → m ∈ priv') ∧
        ((σ'.part g' j).2.2.1.val ℓ).isSome) :
    ShClause σ' priv' g' := by
  obtain ⟨ρ, h⟩ := h
  exact ⟨ρ, proof_shA_frameR g' h hlk fun ℓ R r hl hp i hi hne _ hc => hsl ℓ R r hl hp i hi hne hc⟩

theorem proof_shA_setThr {σ : Cfg 𝔸 S W Fml X} {priv : Finset 𝔸} {g : Part 𝔸 W Fml} (g' : Part 𝔸 W Fml)
    {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (h : ShClause σ priv g)
    (hp : ∀ ℓ : 𝔸, ((σ.part g (.thr t)).2.2.1.val ℓ).isSome → (p.2.2.1.val ℓ).isSome) :
    ShClause (σ.setThr t c p) priv g' := by
  refine proof_shA_frame g' h (fun ℓ R r hl hp' => ⟨R, r, hl, hp'⟩) ?_
  intro ℓ R r _ _ i hi hne hc
  rw [Cfg.slots_setThr]
  by_cases hit : i = .thr t
  · subst hit
    refine ⟨.thr t, Finset.mem_insert_self _ _, hne, Or.inl rfl, ?_⟩
    rw [shA_part_ne_env _ g' g hne, Cfg.part_setThr, Function.update_self]
    exact hp ℓ hc
  · refine ⟨i, Finset.mem_insert_of_mem hi, hne, Or.inl rfl, ?_⟩
    rw [shA_part_ne_env _ g' g hne, Cfg.part_setThr, Function.update_of_ne hit]
    exact hc

end

end SSA.V7f394f5c.SC.Pool
