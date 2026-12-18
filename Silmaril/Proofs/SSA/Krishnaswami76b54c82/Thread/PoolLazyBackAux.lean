module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackHeap.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyBackAux
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V35c1ddb8.SC.Pool (FMap.smul_eq_of_apply FMap.val_apply_of_fix)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {dz : Z → Tree (thrSigF 𝔸 Fml S).R Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

omit [Infinite 𝔸] in
theorem proof_smul_bind_fz
    (hdz : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z, dz (π • z) = π • dz z)
    (π : FinPerm 𝔸) (hπ : ∀ a ∈ G, π a = a) (c : Tree (thrSigF 𝔸 Fml S).R Z) :
    π • Tree.bind c dz = Tree.bind (π • c) dz := by
  rw [Tree.smul_bind]
  congr 1
  funext z
  rw [← hdz π hπ, smul_inv_smul]

theorem BackLib.proof_supports_pool {Q : Type u}
    (hdz : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z, dz (π • z) = π • dz z)
    {U Pc D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {o : LibSt 𝔸 S W Fml Y Q} {gE : Part 𝔸 W Fml}
    {x' : LibSt 𝔸 S W Fml Y Q} (hL : BackLib dz U Pc D σ o gE x')
    (ho : Supports (↑D : Set 𝔸) o.pool) (hσ : Supports (↑D : Set 𝔸) σ) (hPc : Pc ⊆ D)
    (hGD : G ⊆ D) :
    Supports (↑D : Set 𝔸) x'.pool := by
  intro π hπ
  have ho' := ho π hπ
  have hσ' := hσ π hπ
  have hPcπ : ∀ a, π a ∈ Pc ↔ a ∈ Pc := by
    intro a
    constructor
    · intro h
      have e : π (π a) = π a := hπ _ (Finset.mem_coe.2 (hPc h))
      rw [π.injective e] at h
      exact h
    · intro h
      rw [hπ a (Finset.mem_coe.2 (hPc h))]
      exact h
  have hoP : π • o.pool.pool = o.pool.pool := congrArg Cfg.pool ho'
  have hoT : π • o.pool.tok = o.pool.tok := congrArg Cfg.tok ho'
  have hoO : π • o.pool.out = o.pool.out := congrArg Cfg.out ho'
  have hoR : π • o.pool.rest = o.pool.rest := congrArg Cfg.rest ho'
  have hoL : π • o.pool.lk = o.pool.lk := congrArg (fun σ => σ.lk) ho'
  have hoH : π • o.pool.th = o.pool.th := congrArg (fun σ => σ.th) ho'
  have hsP : π • σ.pool = σ.pool := congrArg Cfg.pool hσ'
  have hsT : π • σ.tok = σ.tok := congrArg Cfg.tok hσ'
  have hsR : π • σ.rest = σ.rest := congrArg Cfg.rest hσ'
  have hsL : π • σ.lk = σ.lk := congrArg (fun σ => σ.lk) hσ'
  have hsH : π • σ.th = σ.th := congrArg (fun σ => σ.th) hσ'
  have eL : π • x'.pool.lk = x'.pool.lk := by
    refine FMap.smul_eq_of_apply fun a => ?_
    rw [hL.lk, hL.lk, FMap.val_apply_of_fix hsL, FMap.val_apply_of_fix hoL]
    by_cases ha : a ∈ Pc <;> simp [ha, hPcπ]
  have eH : π • x'.pool.th = x'.pool.th := by
    refine FMap.smul_eq_of_apply fun a => ?_
    rw [hL.th, hL.th, FMap.val_apply_of_fix hsH, FMap.val_apply_of_fix hoH]
    by_cases ha : a ∈ Pc <;> simp [ha, hPcπ]
  have eP : π • x'.pool.pool = x'.pool.pool := by
    refine FMap.smul_eq_of_apply fun a => ?_
    rw [hL.pool, hL.pool, FMap.val_apply_of_fix hsP, FMap.val_apply_of_fix hoP]
    cases o.pool.pool.val a with
    | some e => rfl
    | none =>
      cases σ.pool.val a with
      | none => rfl
      | some e =>
        show some _ = some _
        simp only [Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, proof_smul_bind_fz hdz π (fun a ha => hπ a (Finset.mem_coe.2 (hGD ha)))]
  have eT : π • x'.pool.tok = x'.pool.tok := by
    refine FMap.smul_eq_of_apply fun a => ?_
    rw [hL.tok, hL.tok, FMap.val_apply_of_fix hsT, FMap.val_apply_of_fix hoT]
    cases o.pool.tok.val a with
    | some e => rfl
    | none => rfl
  have eO : π • x'.pool.out = x'.pool.out := by
    rw [hL.out, hoO]
  have eR : π • x'.pool.rest = x'.pool.rest := by
    have h1 := NomSepAlg.join_smul π hL.rest
    rw [hoR, hsR] at h1
    exact join_func h1 hL.rest
  show (⟨π • x'.pool.toTbl, π • x'.pool.pool, π • x'.pool.tok, π • x'.pool.out,
    π • x'.pool.rest⟩ : Cfg 𝔸 S W Fml Y) = x'.pool
  rw [eP, eT, eO, eR]
  show (⟨⟨π • x'.pool.lk, π • x'.pool.th⟩, x'.pool.pool, x'.pool.tok, x'.pool.out,
    x'.pool.rest⟩ : Cfg 𝔸 S W Fml Y) = x'.pool
  rw [eL, eH]

end

end SSA.V76b54c82.SC.Pool
