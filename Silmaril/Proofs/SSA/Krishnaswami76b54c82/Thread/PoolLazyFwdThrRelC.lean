module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrRel.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdThrRelC
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal)
open _root_.SSA.V13afee2b.SC.Pool (ftrN)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt bdPerm tkn)
open _root_.SSA.V35c1ddb8.SC.Pool (BackTbl tkn_smul tkn_subset_of_supports)
open _root_.SSA.V6807f849.SC.Pool (FMap.smul_val_fixed sub_of_slot)
open _root_.SSA.Ve2a996fe.SC.Pool (LzSt.shown_cell_nf)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_ftr2_fml_sub {a z : Part 𝔸 W Fml} {n : 𝔸} {c : LCell Fml} {s : Bool} {R : Fml}
    (h : Sub a z) (ha : a.2.2.1.val n = some c) (hz : z.2.2.1.val n = some (LCell.full s R)) :
    c.fml = R := by
  obtain ⟨r, -, -, hr, -⟩ := h
  have h1 := hr n
  rw [ha, hz] at h1
  cases hrn : r.2.2.1.val n with
  | none =>
    rw [hrn] at h1
    have h2 := OJoin.none_left_iff.1 h1
    obtain rfl := Option.some.inj h2
    rfl
  | some c₀ =>
    rw [hrn] at h1
    have h3 := LCell.cjoin_iff.1 (OJoin.some_iff.1 h1)
    exact h3.1.symm.trans h3.2.1.symm

theorem proof_ftr2_tbl_at {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
    {Q : Type u} [MulAction (FinPerm 𝔸) Q] {bd : FinPerm 𝔸}
    {σl : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y Q} {τ : Cfg 𝔸 S W Fml Y} {n : 𝔸} {φ : Fml}
    (h : BackTbl bd ∅ σl x τ) (hbdn : bd n = n) (hp : n ∉ x.priv)
    (hτ : τ.lk.val n = some (φ, .held)) :
    σl.lk.val n = some (φ, .held) ∧ (∀ e, x.pool.lk.val n = some e → e.2.isHeld = true) ∧
      (x.pool.lk.val n = none → n ∉ x.park.2.2.1.dom) := by
  have htb := h.lk n
  rw [hτ, show (bd • x.pool).lk.val n = (x.pool.lk.val n).map (fun e => bd • e) from
    FMap.smul_val_fixed hbdn x.pool.lk] at htb
  cases hxn : x.pool.lk.val n with
  | none =>
    rw [hxn] at htb
    simp only [Option.map_none] at htb
    by_cases hc : n ∈ (∅ : Finset 𝔸) ∨ n ∈ x.park.2.2.1.dom
    · rw [ite_eq_left hc] at htb
      cases htb
    · rw [ite_eq_right hc] at htb
      exact ⟨htb.symm, fun e he => (by cases he), fun _ hk => hc (Or.inr hk)⟩
  | some e₀ =>
    obtain ⟨R₀, e₁⟩ := e₀
    rw [hxn] at htb
    simp only [Option.map_some] at htb
    cases e₁ with
    | free p₀ =>
      exfalso
      have hc : n ∈ x.priv ∨ (bd • ((R₀, .free p₀) : Fml × LockE (Part 𝔸 W Fml))).2.isHeld =
          false := Or.inr rfl
      rw [ite_eq_left hc] at htb
      have h2 := congrArg Prod.snd (Option.some.inj htb)
      cases h2
    | held =>
      have hc : ¬ (n ∈ x.priv ∨ (bd • ((R₀, .held) : Fml × LockE (Part 𝔸 W Fml))).2.isHeld =
          false) := by
        rintro (h1 | h1)
        · exact hp h1
        · cases h1
      rw [ite_eq_right hc] at htb
      exact ⟨htb.symm, fun e he => by
        obtain rfl := Option.some.inj he.symm
        rfl, fun h => by cases h⟩

theorem proof_ftr2_fml_shown {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 Z]
    {Q : Type u} {σl : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y Q}
    {zl : Part 𝔸 W Fml} {n : 𝔸} {φ : Fml} {c : LCell Fml}
    (hFl : FitsAt sem σl (shown x) zl) (hσ : σl.lk.val n = some (φ, .held)) (hp : n ∉ x.priv)
    (hheld : ∀ e, x.pool.lk.val n = some e → e.2.isHeld = true)
    (hsub : Sub (cell W n c) x.prod) : c.fml = φ := by
  obtain ⟨cz, hcz, hc⟩ := cell_sub hsub
  have hczf : cz.fml = c.fml := by
    rcases hc with rfl | ⟨c₀, h⟩
    · rfl
    · have h' := LCell.cjoin_iff.1 h
      exact h'.2.1.trans h'.1
  have hsh : (shown x).2.2.1.val n = some cz := by
    rw [LzSt.shown_cell_nf x hheld hp, hcz]
  have hsz : Sub (shown x) zl := sub_of_slot (f := σl.part (shown x)) (i := Slot.env) hFl.prod
    Cfg.env_mem_slots
  have hzl : zl.2.2.1.val n = some (LCell.full true φ) := by
    rw [hFl.agree.cells n, show σl.toTbl.lk.val n = σl.lk.val n from rfl, hσ]
    rfl
  rw [← hczf]
  exact proof_ftr2_fml_sub hsz hsh hzl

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
  obtain ⟨hσl, -, -⟩ := proof_ftr2_tbl_at hat.tbl hbdn hp hL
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

end SSA.V76b54c82.SC.Pool
