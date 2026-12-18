module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrRelC.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdThrRel.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdThrRelC
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal)
open _root_.SSA.V13afee2b.SC.Pool (ftrN)
open _root_.SSA.V2a3fbcd1.SC.Pool (bdPerm tkn)
open _root_.SSA.V35c1ddb8.SC.Pool (tkn_smul tkn_subset_of_supports)
open _root_.SSA.V76b54c82.SC.Pool (ftr2_tbl_at)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_ftrPrivTkOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FtrPrivTkOk M sem E own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' q q' B N ℓ r l₀ z l acc hC hat hfit hl hb hacc hMv hF hB _hst hJ ho
    hkp ho'
  obtain ⟨hp, -, ht⟩ := hC
  exfalso
  apply ht
  cases hl
  obtain ⟨ρ, ga, o⟩ := q
  obtain ⟨ρ', ga', o'⟩ := q'
  have hb0 := hb
  cases hb0 with
  | mk hbs hbj =>
  cases hbs with
  | node hs hn hact =>
  cases hn
  cases hact with
  | release _ cl _ hh hj hlk0 hpR hj0 hj1 =>
  cases hMv with
  | node hE hnew =>
  cases hE with
  | node hpl hT =>
  cases hT with
  | release _ cl' _ hh' hjg hlk' hpR' hjg0 hjg1 =>
  rename_i s p p' T₀ κ p₀ p₁ g₀ g₁
  have hsem := H.back.semEq
  obtain ⟨Dl, σl, ql⟩ := l
  have hql : ql = Sum.inl x := hat.st
  subst hql
  have hpool : ρ.pool ≠ FMap.empty := fun h => by
    have hm := FMap.mem_dom_of_eq_some hs
    rw [h] at hm
    simp [FMap.empty] at hm
  obtain ⟨-, hI⟩ := hat.ftb_inv hpool
  have hprodx : BigJoin (x.pool.part ((Env.liberal M sem E F).part x.env)) x.pool.slots x.prod :=
    hI.prodOk
  set bd : FinPerm 𝔸 := bdPerm pre with hbd
  set μ : FinPerm 𝔸 := bd⁻¹ * θ with hμ
  set n : 𝔸 := ftrN θ pre ℓ with hn
  have hμℓ : μ ℓ = n := by rw [hμ, FinPerm.mul_apply]; rfl
  have hpl0 : bd • x.pool.pool = θ • ρ.pool := hat.rest.pool.symm
  have hxpool : x.pool.pool = μ • ρ.pool := by rw [hμ, mul_smul, ← hpl0, inv_smul_smul]
  have htx : x.pool.pool.val (μ s) = some (Tree.node ⟨Sum.inr ThrKind.release, n⟩
      (fun r => μ • κ (μ⁻¹ • r)), μ • p) := by
    rw [hxpool, ← hμℓ]; exact Cfg.pool_smul_node μ hs
  have hjμ : Join (μ • p₀) (cell W n (μ • cl)) (μ • p) := by
    have := NomSepAlg.join_smul μ hj
    rwa [smul_cell, hμℓ] at this
  obtain ⟨Rx, -, hpx⟩ := Cfg.take_thr hprodx htx
  have hnx : n ∈ tkn x.prod := by
    obtain ⟨cz, hcz, -⟩ := cell_sub (Sub.trans (Sub.of_join_right hjμ) (Sub.of_join_left hpx))
    simp [tkn, FMap.mem_dom_of_eq_some hcz]
  have hnw : n ∉ x.wait := fun h => Finset.disjoint_left.1 hI.tkWait hnx h
  have hns : n ∈ x.seen := tkn_subset_of_supports hI.seenProd hnx
  have hbdn : bd n = n := hat.proph.fix hns hnw
  have hθℓ : θ ℓ = n := by
    have : bd n = θ ℓ := by rw [hn, ftrN, FinPerm.apply_inv_self]
    rw [← this, hbdn]

  have hL : ((θ • ρ).withTbl (θ • σr).toTbl).lk.val n = some (θ • cl'.fml, LockE.held) := by
    show (θ • σr.lk).val n = _
    rw [← hθℓ]; exact FMap.smul_val_of_some θ hlk'
  obtain ⟨hσl, -, -⟩ := ftr2_tbl_at hat.tbl hbdn hp hL
  have hr : θ • r ∈ sem (θ • cl'.fml) := hsem θ _ _ hpR'
  have hd := hat.privLk n _ _ hσl _ hr
  show Disjoint (tkn (((bdPerm pre)⁻¹ * θ) • r)) x.priv
  rw [mul_smul, tkn_smul]
  refine Finset.disjoint_left.2 fun a ha hpa => ?_
  obtain ⟨b, hb', rfl⟩ := Finset.mem_map.1 ha
  have hfix : bd (bd⁻¹ b) = bd⁻¹ b :=
    hat.proph.fix (hI.seenPriv hpa) (fun h => Finset.disjoint_left.1 hI.privWait hpa h)
  rw [FinPerm.apply_inv_self] at hfix
  have hpa' : b ∈ x.priv := by
    have : bd⁻¹ b ∈ x.priv := hpa
    rwa [← hfix] at this
  exact Finset.disjoint_left.1 hd hb' hpa'

end

end SSA.V7f394f5c.SC.Pool
