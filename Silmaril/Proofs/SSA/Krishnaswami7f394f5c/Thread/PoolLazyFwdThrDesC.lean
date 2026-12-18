module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrDesB.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdBind.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdFlush.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdThrDes.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdThrDesB.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdThrOutV.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdThrDesC
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt markHeld stripTok)
open _root_.SSA.V15c66f83.SC.Pool (BackPool.of_th SelLk backTbl_lk lkDel_smul_self)
open _root_.SSA.V2a3fbcd1.SC.Pool (BackPool LzSt bdPerm bdPerm_apply_of lib_part_supports tkn)
open _root_.SSA.V35c1ddb8.SC.Pool (BackTbl tkn_subset_of_supports)
open _root_.SSA.V6807f849.SC.Pool (mem_tkn_cell sub_of_slot tkn_cell tkn_join)
open _root_.SSA.V76b54c82.SC.Pool (fty2_shown_split fty2_take_prod shD_des_cells)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Ve4af7af9.SC.Pool (TakesOut)
open _root_.SSA.Vf0941925.SC.Pool (LzSt.ftbOut)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_fty2_case (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FtyCaseOk M sem E own G Rs F τz d Jr fun θ _ x ℓ _ =>
      θ ℓ ∉ x.priv ∧ (∀ e, x.pool.lk.val (θ ℓ) = some e → e.2.isHeld = true) := by
  intro H θ pre gh x D σr σr' q q' B N ℓ r l₀ z l acc hC hat hfit hl hb hacc hMv hF hB htk _hst hJ
    ho hkp ho'
  obtain ⟨hnp, hheld⟩ := hC
  cases hl
  obtain ⟨ρ, ga, o⟩ := q
  obtain ⟨ρ', ga', o'⟩ := q'
  have hb0 := hb
  have hMv0 := hMv
  cases hb0 with
  | mk hbs hbj =>
  cases hbs with
  | node hs hn hT₀ =>
  cases hn
  cases hT₀ with
  | destroy _ R _ hjp hT₀l hjp' =>
  cases hMv with
  | node hE hnew =>
  cases hE with
  | node hplain hT =>
  cases hT with
  | destroy _ R' _ hjg hσl hjg' =>
  rename_i s p p' T₀ κ p₀ g₀
  have hW := H.back.w1
  obtain ⟨Dl, σl, ql⟩ := l
  have hql : ql = Sum.inl x := hat.st
  subst hql

  have hpool : ρ.pool ≠ FMap.empty := fun h => by
    have hm := FMap.mem_dom_of_eq_some hs
    rw [h] at hm
    simp [FMap.empty] at hm

  have hRR : R' = R := by
    have h1 : Sub p ga := by
      have := sub_of_slot hat.prodR (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some hs))
      rwa [Cfg.part_thr_of hs] at this
    have h2 := cell_full_sub ((Sub.of_join_right hjp).trans h1)
    have h3 := cell_full_sub (Sub.of_join_right hjg)
    rw [h2] at h3
    exact (congrArg LCell.fml (Option.some.inj h3)).symm
  subst hRR

  obtain ⟨hfixx, -, -, -⟩ := fty2_fix hat.toFwdAtW hs hjp
  set n : 𝔸 := θ ℓ with hn
  set π : FinPerm 𝔸 := bdPerm pre with hπ
  have hxheld : ∀ e, (π • x.pool).lk.val n = some e → e.2.isHeld = true := by
    intro e he
    have e2 : (π • x.pool).lk.val n = (x.pool.lk.val n).map (π • ·) := by
      show (π • x.pool.lk).val n = _
      rw [FMap.smul_val, FinPerm.inv_apply_of_fixes hfixx]
    rw [e2] at he
    obtain ⟨e0, he0, rfl⟩ := Option.map_eq_some_iff.1 he
    show (π • e0.2).isHeld = true
    rw [LockE.smul_isHeld]
    exact hheld e0 he0
  have hlkR : ((θ • ρ).withTbl (θ • σr).toTbl).lk.val n = some (θ • R', LockE.free (θ • r)) :=
    FMap.smul_val_of_some θ hσl
  have hσln : σl.lk.val n = some (θ • R', LockE.free (θ • r)) := by
    have e := hat.tbl.lk n
    rw [hlkR] at e
    revert e
    cases h0 : (π • x.pool).lk.val n with
    | none =>
      intro e
      dsimp only at e
      split_ifs at e with hc
      exact e.symm
    | some e0 =>
      intro e
      dsimp only at e
      rw [ite_eq_right (by
        rintro (h | h)
        · exact hnp h
        · rw [hxheld e0 h0] at h; cases h)] at e
      exact e.symm

  set lbl : MvLbl 𝔸 W Fml Z := .node (.destroy n (θ • r)) with hlbl
  have hnames_l : lbl.names = {n} ∪ supp (𝔸 := 𝔸) (θ • r) := rfl
  have hgiven_l : lbl.given = supp (𝔸 := 𝔸) (θ • r) := rfl
  have hlsub : ∀ s₁ : Finset 𝔸, Supports (↑s₁ : Set 𝔸) σl → lbl.names ⊆ s₁ := by
    intro s₁ hs₁
    have hlk₁ := (Tbl.supports_iff.1 (Cfg.supports_tbl hs₁)).1
    have h1 : n ∈ s₁ := FMap.dom_subset_of_supports hlk₁ (FMap.mem_dom_of_eq_some hσln)
    have h2 : supp (𝔸 := 𝔸) (θ • r) ⊆ s₁ := by
      have h3 := FMap.supports_val hlk₁ hσln
      refine supp_subset (fun π' hπ' => ?_)
      exact LockE.free.inj (congrArg Prod.snd (h3 π' hπ'))
    rw [hnames_l]
    exact Finset.union_subset (Finset.singleton_subset_iff.2 h1) h2
  obtain ⟨-, hIx⟩ := hat.toFwdAtW.ftb_inv hpool
  have hwx : Disjoint lbl.names x.wait := by
    obtain ⟨s₁, hs₁, hd⟩ := hIx.conf
    exact Finset.disjoint_of_subset_left (hlsub s₁ hs₁) (Finset.disjoint_union_right.1 hd).1
  have hgD : lbl.given ⊆ Dl := by
    rw [hgiven_l]
    exact Finset.subset_union_right.trans (hnames_l ▸ hlsub Dl hat.knownL.pool)

  obtain ⟨y, pre', hyx, hpre', hsh, hpriv, hwait, hpoolEq, hparkEq, haty⟩ :=
    fwdBindOk E own G Rs F τz d Jr H θ pre gh x (D, σr, (ρ, ga, o)) Dl σl lbl hat.toFwdAtW
      hgD hwx

  obtain ⟨-, hIy⟩ := haty.ftb_inv hpool
  obtain ⟨hfixy, hμy, hmemy, htxy⟩ := fty2_fix haty hs hjp
  set π' : FinPerm 𝔸 := bdPerm pre' with hπ'
  set μ' : FinPerm 𝔸 := π'⁻¹ * θ with hμ'
  have hπμ' : π' * μ' = θ := by rw [hμ', mul_inv_cancel_left]
  have hyheld : ∀ e, y.pool.lk.val n = some e → e.2.isHeld = true := by
    intro e he
    have h1 : (π • x.pool).lk.val n = some (π' • e) := by
      rw [← hpoolEq]
      show (π' • y.pool.lk).val n = _
      rw [FMap.smul_val, FinPerm.inv_apply_of_fixes hfixy, he]
      rfl
    have h2 := hxheld _ h1
    rwa [show (π' • e).2 = π' • e.2 from rfl, LockE.smul_isHeld] at h2
  have hnpy : n ∉ y.priv := by rw [hpriv]; exact hnp
  have hwy : Disjoint lbl.names y.wait := hwx.mono_right hwait

  have hfixr : π' • (θ • r) = θ • r := by
    refine smul_eq_of_fixes_supp fun a ha => bdPerm_apply_of (fun b hb e => ?_) (fun b hb e => ?_)
    · have h1 : b.1 ∈ y.wait := haty.proph.wait b hb
      rw [e] at h1
      exact Finset.disjoint_left.1 hwy (by rw [hnames_l]; exact Finset.mem_union_right _ ha) h1
    · exact (hpre' b hb).2 (by rw [hgiven_l, e]; exact ha)
  have hμr : μ' • r = θ • r := by
    rw [hμ', mul_smul, inv_smul_eq_iff, hfixr]

  have hpoy : BigJoin (y.pool.part ((Env.liberal M sem E F).part y.env)) y.pool.slots y.prod :=
    hIy.prodOk
  obtain ⟨Rr, hRr, hpR⟩ := Cfg.take_thr hpoy htxy
  have hjl : Join (μ' • p₀) (cell W n (LCell.full false (μ' • R'))) (μ' • p) := by
    have := NomSepAlg.join_smul μ' hjp
    rwa [smul_cell, hμy] at this
  have hjl' : Join (μ' • p₀) (θ • r) (μ' • p') := by
    have := NomSepAlg.join_smul μ' hjp'
    rwa [hμr] at this
  obtain ⟨A, hA1, hA2⟩ := join_assoc (join_comm hjl) hpR
  have hA2' : Join A (cell W n (LCell.full false (μ' • R'))) y.prod := join_comm hA2

  set Hy : Finset 𝔸 := (y.pool.lk.dom \ y.priv).filter fun ℓ =>
    (y.pool.lk.val ℓ).map (fun e => e.2.isHeld) = some false with hHy
  have hnHy : n ∉ Hy := by
    intro h
    rw [hHy, Finset.mem_filter] at h
    obtain ⟨e, he, hef⟩ := Option.map_eq_some_iff.1 h.2
    rw [hyheld e he] at hef
    cases hef
  have hshy : (shown y) = markHeld Hy (stripTok y.priv y.prod) := rfl
  have hj1 : Join (markHeld Hy (stripTok y.priv A)) (cell W n (LCell.full false (μ' • R')))
      (shown y) := by
    rw [hshy]; exact fty2_shown_split hA2' hnpy hnHy

  obtain ⟨zl, hFl⟩ := haty.fitL
  have hsz : Sub (shown y) zl :=
    sub_of_slot (f := σl.part (shown y)) (i := Slot.env) hFl.prod Cfg.env_mem_slots
  have hRθ : μ' • R' = θ • R' := by
    have h1 := cell_full_sub ((Sub.of_join_right hj1).trans hsz)
    have h2 := hFl.agree.cells n
    rw [h1, show σl.toTbl.lk.val n = σl.lk.val n from rfl, hσln] at h2
    exact congrArg LCell.fml (Option.some.inj h2)
  rw [hRθ] at hj1 hjl hA2'
  have hns : Slot.lock n ∈ σl.slots := Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hσln)
  have hpn : σl.part (shown y) (Slot.lock n) = θ • r := by
    rw [Cfg.part_lock_of hσln]; rfl
  obtain ⟨w, hw⟩ : ∃ w, Join (markHeld Hy (stripTok y.priv A)) (θ • r) w := by
    obtain ⟨e, E', he, hjE, -, hiE⟩ :=
      BigJoin.take2 Cfg.env_mem_slots hns (fun h => by cases h) hFl.prod
    rw [hpn] at hjE
    have hiE' : Join (shown y) E' zl := hiE
    obtain ⟨hf, hf1, -⟩ := join_assoc' hiE' hjE
    obtain ⟨ac, hac, -⟩ := join_xchg hj1 hf1
    exact ⟨ac, hac⟩

  have hr0 : Disjoint (tkn (θ • r)) y.priv := by
    have h := haty.slotPriv (Slot.lock n) hns
    rwa [hpn] at h
  have hHP : Disjoint Hy y.priv := Finset.disjoint_left.2 fun m hm hmp => by
    rw [hHy, Finset.mem_filter, Finset.mem_sdiff] at hm
    exact hm.1.2 hmp
  have hHA : ∀ m ∈ Hy, ∃ c, A.2.2.1.val m = some c ∧ c.held = false := by
    intro m hm
    have hm0 := hm
    rw [hHy, Finset.mem_filter, Finset.mem_sdiff] at hm
    obtain ⟨⟨-, hmp⟩, hmf⟩ := hm
    obtain ⟨⟨Rm, em⟩, he, hef⟩ := Option.map_eq_some_iff.1 hmf
    cases em with
    | held => simp [LockE.isHeld] at hef
    | free rm =>
      obtain ⟨cl, hcl, hclf⟩ := hIy.cpFree m Rm rm he hmp
      have hmn : m ≠ n := fun h => hnHy (h ▸ hm0)
      refine ⟨cl, ?_, hclf⟩
      have h1 := (part_join_iff.1 hA2').2.2.1 m
      have h2 : (cell W n (LCell.full false (θ • R'))).2.2.1.val m = none :=
        FMap.val_eq_none fun h' => hmn (by
          have := mem_tkn_cell h'
          rwa [tkn_cell, Finset.mem_singleton] at this)
      rw [h2] at h1
      rw [← OJoin.none_right_iff.1 h1]
      exact hcl
  obtain ⟨xg, hxg, hshw⟩ := fty2_take_prod hw hr0 hHP hHA
  obtain ⟨v, hv1, hv2⟩ := join_xchg hA1 hxg
  obtain rfl := join_func hjl' hv1
  have hts : Slot.thr (μ' s) ∈ y.pool.slots :=
    Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some htxy)
  set xp : Cfg 𝔸 S W Fml Y := y.pool.setThr (μ' s)
    ((fun r => μ' • κ (μ'⁻¹ • r)) PUnit.unit) (μ' • p') with hxp
  have hprod : BigJoin (xp.part ((Env.liberal M sem E F).part y.env)) xp.slots xg := by
    rw [hxp, Cfg.part_setThr, Cfg.slots_setThr, Finset.insert_eq_of_mem hts]
    exact BigJoin.replace hts hRr hv2

  have hbsl : BStep M sem y.pool (μ' s) ∅ (supp (𝔸 := 𝔸) (θ • r))
      (.node (.destroy n (θ • r))) xp :=
    BStep.node htxy NodeOf.destroy
      (TAct.destroy (T := y.pool.toTbl.lkIns n (θ • R', .free (θ • r))) n (θ • R') (θ • r) hjl
        (FMap.val_insert_self _ _ _) hjl')

  set y' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) := (LzSt.ftbOut y) xp xg ∅ lbl with hy'
  have hshy' : (shown y') = w := by rw [← hshw]; rfl
  have hTL : TAct sem σl.toTbl (shown y) (.destroy n (θ • r)) (σl.toTbl.lkDel n) w :=
    TAct.destroy n (θ • R') (θ • r) hj1 hσln hw
  have hMl : Move sem σl (shown y) lbl (σl.withTbl (σl.toTbl.lkDel n)) (shown y') := by
    rw [hshy']; exact Move.node (EAct.node trivial hTL) (Finset.disjoint_empty_left _)
  have hFl' : Fits sem (σl.withTbl (σl.toTbl.lkDel n)) (shown y') := by
    rw [hshy']; exact TAct.fitsAt_env hTL trivial hFl

  have hmvR : (sys M sem (Env.goOn M sem E F d)).move (D, σr, (ρ, ga, o)) acc
      (D ∪ supp (𝔸 := 𝔸) r ∪ supp (𝔸 := 𝔸) z.1, σr.withTbl (σr.toTbl.lkDel ℓ),
        (ρ.setThr s (κ PUnit.unit) p', ga', o)) :=
    EMove.mk hfit (Or.inl ⟨RsThr.thr (LRel.node _) hb, hacc⟩) hMv0 hF hB

  obtain ⟨s₀, hs₀D, hs₀σ, hs₀q, hs₀θ⟩ := hat.names
  have hs₀ρ : Supports (↑s₀ : Set 𝔸) ρ := fun π hπ =>
    congrArg (fun q : (Env.goOn M sem E F d).Q => q.1) (hs₀q π hπ)
  have hs₀o : Supports (↑s₀ : Set 𝔸) o := fun π hπ =>
    congrArg (fun q : (Env.goOn M sem E F d).Q => q.2.2) (hs₀q π hπ)
  have hσlk₀ := (Tbl.supports_iff.1 (Cfg.supports_tbl hs₀σ)).1
  have hℓ₀ : ℓ ∈ s₀ := FMap.dom_subset_of_supports hσlk₀ (FMap.mem_dom_of_eq_some hσl)
  have hr₀ : supp (𝔸 := 𝔸) r ⊆ s₀ := by
    have h1 := FMap.supports_val hσlk₀ hσl
    refine supp_subset (fun π' hπ' => ?_)
    exact LockE.free.inj (congrArg Prod.snd (h1 π' hπ'))
  have hσ's : Supports (↑s₀ : Set 𝔸) (σr.withTbl (σr.toTbl.lkDel ℓ)) :=
    Cfg.supports_withTbl hs₀σ (Tbl.supports_lkDel (Cfg.supports_tbl hs₀σ) hℓ₀)
  have hbs : BStep M sem ρ s ∅ (supp r) (.node (.destroy ℓ r)) (ρ.setThr s (κ PUnit.unit) p') :=
    BStep.node hs NodeOf.destroy (TAct.destroy ℓ R' r hjp hT₀l hjp')
  obtain ⟨hρ's, -⟩ := BStep.supports hW H.back.pers H.back.noInv hbs hs₀ρ
  have e0 : s₀ ∪ ∅ ∪ (MvLbl.node (Lbl.destroy ℓ r) : MvLbl 𝔸 W Fml Y).given = s₀ := by
    show s₀ ∪ ∅ ∪ supp r = s₀
    rw [Finset.union_empty, Finset.union_eq_left.2 hr₀]
  rw [e0] at hρ's
  have hgas : Supports (↑s₀ : Set 𝔸) ga' :=
    Cfg.supports_prod hρ's (lib_part_supports hs₀o) hbj
  have hq's : Supports (↑s₀ : Set 𝔸)
      ((ρ.setThr s (κ PUnit.unit) p', ga', o) : (Env.goOn M sem E F d).Q) := fun π hπ =>
    Prod.ext (hρ's π hπ) (Prod.ext (hgas π hπ) (hs₀o π hπ))
  have hs'D : s₀ ⊆ D ∪ supp r ∪ supp z.1 :=
    hs₀D.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have hs'θ : ∀ a ∈ s₀, θ a ∈ Dl ∪ supp (𝔸 := 𝔸) (θ • r) ∪ supp (𝔸 := 𝔸) zl.1 := fun a ha =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (hs₀θ a ha))

  have hyenv : y.env = x.env := haty.env.trans hat.env.symm
  have hnd : n ∈ σl.lk.dom := FMap.mem_dom_of_eq_some hσln
  have hhid : Disjoint lbl.names y.env.free := by
    rw [hyenv, hnames_l]
    refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_singleton_left.2 fun h => ?_, ?_⟩
    · exact Finset.disjoint_left.1 hat.keyFree
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_right _ hnd))))) h
    · exact htk (.node (.destroy n (θ • r)))
        (show TakesOut pre x (θ • (MvLbl.node (.destroy ℓ r) : MvLbl 𝔸 W Fml Zr)) from
          fun e he => ⟨hnp, hxheld e he⟩) (LRel.node _)

  have hnseen : n ∈ y.seen := tkn_subset_of_supports hIy.seenProd hmemy
  have hpre : ∀ b ∈ pre', b.2 ∉ ∅ ∪ lbl.names := by
    intro b hb h
    rw [Finset.empty_union, hnames_l, Finset.mem_union, Finset.mem_singleton] at h
    rcases h with h | h
    · exact haty.proph.seen b hb (h ▸ hnseen)
    · exact (hpre' b hb).2 (by rw [hgiven_l]; exact h)

  have hpl : π' • y.pool.pool = θ • ρ.pool := haty.rest.pool.symm
  have hπμs : π' (μ' s) = θ s := by rw [← FinPerm.mul_apply, hπμ']
  have he2 : π' • (((fun r => μ' • κ (μ'⁻¹ • r)) PUnit.unit : Tree (thrSigF 𝔸 Fml S).R Y),
      μ' • p') = θ • (κ PUnit.unit, p') := by
    show (π' • (μ' • κ (μ'⁻¹ • PUnit.unit)), π' • (μ' • p')) = (θ • κ PUnit.unit, θ • p')
    refine Prod.ext ?_ ?_
    · show π' • μ' • κ (μ'⁻¹ • PUnit.unit) = θ • κ PUnit.unit
      rw [← mul_smul, hπμ']
    · show π' • μ' • p' = θ • p'
      rw [← mul_smul, hπμ']
  have hrest0 : BackPool π' σl y' (θ • ρ.setThr s (κ PUnit.unit) p') := by
    refine ⟨?_, haty.rest.tok, haty.rest.out, haty.rest.rest⟩
    show θ • (ρ.pool.insert s (κ PUnit.unit, p')) =
      π' • (y.pool.pool.insert (μ' s) ((fun r => μ' • κ (μ'⁻¹ • r)) PUnit.unit, μ' • p'))
    rw [FMap.smul_insert, FMap.smul_insert, hpl, hπμs, he2]
  have hrest : BackPool π' (σl.withTbl (σl.toTbl.lkDel n)) y'
      (θ • ρ.setThr s (κ PUnit.unit) p') := BackPool.of_th hrest0 rfl

  have hsel : SelLk π' ∅ y n := by
    refine ⟨fun e he hc => ?_, fun he hc => ?_⟩
    · rw [hpoolEq] at he
      rcases hc with hc | hc
      · exact hnpy hc
      · rw [hxheld e he] at hc; cases hc
    · have e := haty.tbl.lk n
      rw [hlkR, he] at e
      dsimp only at e
      rw [ite_eq_left hc] at e
      cases e
  have htbl0 := backTbl_lk haty.tbl n hsel
    (σ' := σl.withTbl (σl.toTbl.lkDel n))
    (τ' := (θ • ρ.setThr s (κ PUnit.unit) p').withTbl
      (θ • σr.withTbl (σr.toTbl.lkDel ℓ)).toTbl)
    (fun m hm => by
      show (σl.lk.erase n).val m = σl.lk.val m
      exact FMap.val_erase_of_ne _ hm)
    (fun m hm => by
      show (θ • σr.toTbl.lkDel ℓ).lk.val m = (θ • σr.toTbl).lk.val m
      rw [Tbl.smul_lkDel]
      exact FMap.val_erase_of_ne _ hm)
    (by
      show (θ • σr.toTbl.lkDel ℓ).lk.val n = (σl.lk.erase n).val n
      rw [lkDel_smul_self, FMap.val_erase_self]) rfl rfl
  have htbl : BackTbl π' ∅ (σl.withTbl (σl.toTbl.lkDel n)) y'
      ((θ • ρ.setThr s (κ PUnit.unit) p').withTbl
        (θ • σr.withTbl (σr.toTbl.lkDel ℓ)).toTbl) := ⟨htbl0.lk, htbl0.th⟩

  have htk' : Disjoint (tkn xg) y.env.free := by
    rw [tkn_join hxg]
    refine Finset.disjoint_union_left.2 ⟨haty.tkFree.mono_left ?_, ?_⟩
    · rw [tkn_join hA2']; exact Finset.subset_union_left
    · have h := haty.slotFree (Slot.lock n) hns
      rwa [hpn] at h
  refine fwdMoveTo_of_W (fwdFlushOk E own G Rs F τz d Jr) H ?_
  exact fwdThr_out_skelV (θ' := θ) H haty hat.toFwdAtW (hyx.imp id fun h => ⟨h, rfl⟩) hsh
    (fun b hb => (hpre' b hb).1) hpriv hpoolEq
    (fun _ _ => rfl) hpool hmvR hacc hFl (LRel.node _) hbsl rfl (fun _ _ h => by cases h)
    (fun _ _ h => by cases h) hprod hhid hwy
    (fun a ha => Finset.mem_union_right _ (by rw [hnames_l]; exact Finset.mem_union_right _ ha))
    hMl hFl' (Finset.disjoint_empty_left _) ⟨s₀, hs'D, hσ's, hq's, hs'θ⟩
    ⟨haty.round.pool, haty.round.out, haty.round.tok, haty.round.rest⟩ hpre hrest htbl
    hat.restTbl ho hbj htk' (hkp hpool) (ho' (hkp hpool)) hF
    (shD_setThr_of (σ := y.pool) haty.cpShare (fun m R₁ r₁ hl₁ _ hc => by
      have hmn : m ≠ n := fun e => by
        subst e
        have := hyheld _ hl₁
        cases this
      rw [Cfg.part_thr_of htxy] at hc
      exact shD_des_cells hjl hjl' m hmn (Or.inl hc)) _)

theorem proof_ftyOutOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FtyOutOk M sem E own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' q q' B N ℓ r l₀ z l acc hC
  exact proof_fty2_case E own G Rs F τz d Jr H θ pre gh x D σr σr' q q' B N ℓ r l₀ z l acc
    ⟨hC.1, hC.2.1⟩

theorem proof_ftyBindOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FtyBindOk M sem E own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' q q' B N ℓ r l₀ z l acc hC
  exact proof_fty2_case E own G Rs F τz d Jr H θ pre gh x D σr σr' q q' B N ℓ r l₀ z l acc
    ⟨hC.1, hC.2.1⟩

theorem proof_fwdThrDestroyOk' (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FwdThrDestroyOk M sem E own G Rs F τz d Jr :=
  fwdThrDestroyOk E own G Rs F τz d Jr (proof_ftyOutOk E own G Rs F τz d Jr)
    (proof_ftyBindOk E own G Rs F τz d Jr)

end

end SSA.V7f394f5c.SC.Pool
