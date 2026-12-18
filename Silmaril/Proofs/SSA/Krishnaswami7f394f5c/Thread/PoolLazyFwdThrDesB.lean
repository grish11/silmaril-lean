module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdThrDesA.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdThrDesB
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt bdPerm tkn)
open _root_.SSA.V35c1ddb8.SC.Pool (tkn_subset_of_supports)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V6807f849.SC.Pool (sub_of_slot tkn_cell tkn_mono)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_fty2_fix {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr : Cfg 𝔸 S W Fml Zr} {ρ : Cfg 𝔸 S W Fml Y} {ga : Part 𝔸 W Fml}
    {o : LibSt 𝔸 S W Fml Y E.Q} {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh y (D, σr, (ρ, ga, o)) (Dl, σl, Sum.inl y))
    {s ℓ : 𝔸} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R Y}
    {p p₀ : Part 𝔸 W Fml} {R : Fml}
    (hs : ρ.pool.val s = some (Tree.node ⟨.inr .destroy, ℓ⟩ κ, p))
    (hj : Join p₀ (cell W ℓ (LCell.full false R)) p) :
    bdPerm pre (θ ℓ) = θ ℓ ∧ ((bdPerm pre)⁻¹ * θ) ℓ = θ ℓ ∧ θ ℓ ∈ tkn y.prod ∧
      y.pool.pool.val (((bdPerm pre)⁻¹ * θ) s) = some (Tree.node ⟨.inr .destroy, θ ℓ⟩
        (fun r => ((bdPerm pre)⁻¹ * θ) • κ (((bdPerm pre)⁻¹ * θ)⁻¹ • r)),
        ((bdPerm pre)⁻¹ * θ) • p) := by
  set π : FinPerm 𝔸 := bdPerm pre with hπ
  set μ : FinPerm 𝔸 := π⁻¹ * θ with hμ
  have hπμ : π * μ = θ := by rw [hμ, mul_inv_cancel_left]
  have hpool : ρ.pool ≠ FMap.empty := fun h => by
    have hm := FMap.mem_dom_of_eq_some hs
    rw [h] at hm
    simp [FMap.empty] at hm
  obtain ⟨-, hI⟩ := hat.ftb_inv hpool
  have hpl : π • y.pool.pool = θ • ρ.pool := hat.rest.pool.symm
  have hxpool : y.pool.pool = μ • ρ.pool := by
    rw [hμ, mul_smul, ← hpl, inv_smul_smul]
  have htx : y.pool.pool.val (μ s) = some (Tree.node ⟨.inr .destroy, μ ℓ⟩
      (fun r => μ • κ (μ⁻¹ • r)), μ • p) := by
    rw [hxpool]; exact Cfg.pool_smul_node μ hs
  have hpo : BigJoin (y.pool.part ((Env.liberal M sem E F).part y.env)) y.pool.slots y.prod :=
    hI.prodOk
  have hsub : Sub (μ • p) y.prod := by
    have := sub_of_slot hpo (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some htx))
    rwa [Cfg.part_thr_of htx] at this
  have hjl : Join (μ • p₀) (cell W (μ ℓ) (LCell.full false (μ • R))) (μ • p) := by
    have := NomSepAlg.join_smul μ hj
    rwa [smul_cell] at this
  have hmem : μ ℓ ∈ tkn y.prod := by
    refine tkn_mono (Sub.trans (Sub.of_join_right hjl) hsub) ?_
    rw [tkn_cell]; exact Finset.mem_singleton_self _
  have hseen : μ ℓ ∈ y.seen := tkn_subset_of_supports hI.seenProd hmem
  have hwait : μ ℓ ∉ y.wait := Finset.disjoint_left.1 hI.tkWait hmem
  have hfix : π (μ ℓ) = μ ℓ := hat.proph.fix hseen hwait
  have hθ : θ ℓ = μ ℓ := by rw [← hπμ, FinPerm.mul_apply, hfix]
  refine ⟨by rw [hθ]; exact hfix, hθ.symm, hθ ▸ hmem, ?_⟩
  rw [hθ]
  exact htx

end

end SSA.V7f394f5c.SC.Pool
