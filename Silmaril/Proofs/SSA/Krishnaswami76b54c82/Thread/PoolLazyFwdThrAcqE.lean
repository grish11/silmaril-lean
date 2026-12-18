module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdBind.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrAcqD.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrOutV.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdThrAcqE
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal markHeld stripTok)
open _root_.SSA.V15c66f83.SC.Pool (cell_of_join_cell)
open _root_.SSA.V2a3fbcd1.SC.Pool (BackPool bdPerm lib_part_supports tkn tkn_subset_of_join)
open _root_.SSA.V35c1ddb8.SC.Pool (BackTbl tkn_subset_of_supports)
open _root_.SSA.V6807f849.SC.Pool (CellFree CellFree.of_sub tkn_cell tkn_join tkn_subset_supp)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn RoundPool)
open _root_.SSA.Ve2a996fe.SC.Pool (LzSt.shown_cell_nf)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)
open _root_.SSA.Ve4af7af9.SC.Pool (TakesOut)
open _root_.SSA.Vf0941925.SC.Pool (LzSt.ftbOut)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_fta2_isHeld_smul {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml]
    (π : FinPerm 𝔸) (e : Fml × LockE (Part 𝔸 W Fml)) :
    (π • e).2.isHeld = e.2.isHeld := by
  obtain ⟨R, e⟩ := e
  cases e <;> rfl

theorem proof_fta2_out (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FtaCaseOk M sem E own G Rs F τz d Jr fun θ _ x ℓ _ =>
      θ ℓ ∉ x.priv ∧ ∀ R r', x.pool.lk.val (θ ℓ) ≠ some (R, .free r') := by
  intro H θ pre gh x D σr σr' q q' B N ℓ r l₀ z l acc hC hat hfit hl hb hacc hMv hF hB htk _hst hJ
    ho hkp ho'
  refine fwdMoveTo_of_W (fwdFlushOk E own G Rs F τz d Jr) H ?_
  cases hl
  obtain ⟨ρ, ga, o⟩ := q
  obtain ⟨ρ', ga', o'⟩ := q'
  have hb0 := hb
  cases hb0 with
  | mk hbs hbj =>
  cases hbs with
  | node hs hn hT =>
  cases hn with
  | acquire =>
  cases hT with
  | acquire _ cl _ hh hj hlT hj₁ hj' =>
  cases hMv with
  | node hE hnew =>
  cases hE with
  | node hpl hT' =>
  cases hT' with
  | acquire _ cl' _ hh' hjR hlR hj₁R hjrR =>
  rename_i s p pa T₀ κ p₀ p₁ p₀R p₁R
  have hW := H.back.w1
  have hsem := H.back.semEq
  obtain ⟨Dl, σl, ql⟩ := l
  have hql : ql = Sum.inl x := hat.st
  subst hql
  have hpool : ρ.pool ≠ FMap.empty := fun h => by
    have hm := FMap.mem_dom_of_eq_some hs
    rw [h] at hm
    simp [FMap.empty] at hm
  obtain ⟨hnp, hnf⟩ := hC
  set n : 𝔸 := θ ℓ with hn
  set bd : FinPerm 𝔸 := bdPerm pre with hbd
  obtain ⟨-, hIx⟩ := hat.toFwdAtW.ftb_inv hpool

  have hbdx : (bd • x.pool).lk.val n = (x.pool.lk.val n).map fun b => bd • b :=
    fta2_smul_val_fix (m := x.pool.lk) (fun b hb =>
      fta_fix_own hat.toFwdAtW hpool (Finset.mem_union_left _ hb)) n
  have hxheld : ∀ e, (bd • x.pool).lk.val n = some e → e.2.isHeld = true := by
    intro e he
    rw [hbdx] at he
    obtain ⟨⟨R, e₀⟩, he₀, rfl⟩ := Option.map_eq_some_iff.1 he
    rw [proof_fta2_isHeld_smul]
    cases e₀ with
    | free r' => exact absurd he₀ (hnf R r')
    | held => rfl

  have hθlk : (θ • σr).lk.val n = some (θ • (cl'.fml, LockE.free r)) := FMap.smul_val_of_some θ hlR
  have hσl : σl.lk.val n = some (θ • cl'.fml, LockE.free (θ • r)) := by
    have h := hat.tbl.lk n
    have h' : (θ • σr).lk.val n = _ := h
    rw [hθlk] at h'
    cases hc : (bd • x.pool).lk.val n with
    | none =>
      rw [hc] at h'
      simp only at h'
      split_ifs at h' with h1
      exact h'.symm
    | some e =>
      rw [hc] at h'
      simp only at h'
      rw [ite_eq_right (by rintro (h1 | h1); exacts [hnp h1, by rw [hxheld e hc] at h1; cases h1])] at h'
      exact h'.symm

  set lbl : MvLbl 𝔸 W Fml Z := .node (.acquire n (θ • r)) with hlbl
  have hK : Supports (↑Dl : Set 𝔸) σl := hat.knownL.pool
  have hrsupp : ∀ {s₁ : Finset 𝔸}, Supports (↑s₁ : Set 𝔸) σl → n ∈ s₁ ∧ supp (θ • r) ⊆ s₁ := by
    intro s₁ hs₁
    obtain ⟨h1, -, h3⟩ := Tbl.supports_lk (Cfg.supports_tbl hs₁) hσl
    refine ⟨h1, supp_subset fun π hπ => ?_⟩
    have h := h3 π hπ
    rw [LockE.smul_free] at h
    exact LockE.free.inj h
  have hgivD : lbl.given ⊆ Dl := (hrsupp hK).2
  have hw0 : Disjoint lbl.names x.wait := by
    obtain ⟨sc, hsc, hscw⟩ := hIx.conf
    obtain ⟨h1, h2⟩ := hrsupp hsc
    have hd : Disjoint sc x.wait := (Finset.disjoint_union_right.1 hscw).1
    refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_singleton_left.2 fun h =>
      Finset.disjoint_left.1 hd h1 h, hd.mono_left h2⟩
  obtain ⟨y, pre', hyx, hpre', hsh2, hpriv, hwait, hpeq, hpkeq, haty⟩ :=
    fwdBindOk E own G Rs F τz d Jr H θ pre gh x (D, σr, (ρ, ga, o)) Dl σl lbl hat.toFwdAtW
      hgivD hw0

  obtain ⟨-, hI⟩ := haty.ftb_inv hpool
  have hyenv : y.env = x.env := haty.env.trans hat.env.symm
  set bd' : FinPerm 𝔸 := bdPerm pre' with hbd'
  set μ : FinPerm 𝔸 := bd'⁻¹ * θ with hμ
  have hbdμ : bd' * μ = θ := by rw [hμ, mul_inv_cancel_left]
  have hpl' : bd' • y.pool.pool = θ • ρ.pool := haty.rest.pool.symm
  have hypool : y.pool.pool = μ • ρ.pool := by rw [hμ, mul_smul, ← hpl', inv_smul_smul]
  have htx : y.pool.pool.val (μ s) = some (Tree.node ⟨Sum.inr ThrKind.acquire, μ • ℓ⟩
      (fun r => μ • κ (μ⁻¹ • r)), μ • p) := by
    rw [hypool]; exact Cfg.pool_smul_node μ hs
  have hjl : Join (μ • p₀) (cell W (μ • ℓ) (μ • cl)) (μ • p) := by
    have h := NomSepAlg.join_smul μ hj; rw [smul_cell] at h; exact h
  have hj₁l : Join (μ • p₀) (cell W (μ • ℓ) ((μ • cl).setHeld true)) (μ • p₁) := by
    have h := NomSepAlg.join_smul μ hj₁; rw [smul_cell] at h; exact h
  have hj'l : Join (μ • p₁) (μ • r) (μ • pa) := NomSepAlg.join_smul μ hj'
  have hprodOk : BigJoin (y.pool.part ((Env.liberal M sem E F).part y.env)) y.pool.slots y.prod :=
    hI.prodOk
  obtain ⟨Fr, hFr, hjFr⟩ := Cfg.take_thr hprodOk htx
  have hmem : μ • ℓ ∈ tkn y.prod := by
    obtain ⟨c, hc, -, -⟩ := cell_of_join_cell hjl
    exact tkn_subset_of_join hjFr (Finset.mem_union_left _ (Finset.mem_union_right _
      (FMap.mem_dom_of_eq_some hc)))
  have hseen : μ • ℓ ∈ y.seen := tkn_subset_of_supports hI.seenProd hmem
  have hbdℓ : bd' (μ • ℓ) = μ • ℓ :=
    haty.proph.fix hseen (Finset.disjoint_left.1 hI.tkWait hmem)
  have hμℓ : (μ • ℓ : 𝔸) = n := by
    have h : bd' (μ ℓ) = n := by rw [← FinPerm.mul_apply, hbdμ]
    show μ ℓ = n
    rw [← h]; exact hbdℓ.symm
  have hbdn : bd' n = n := hμℓ ▸ hbdℓ

  have hbdr : ∀ a ∈ supp (𝔸 := 𝔸) (θ • r), bd' a = a := fun a ha =>
    fta2_bd_fix_of (V := x.wait) (fun b hb => hwait (haty.proph.wait b hb))
      (fun h => Finset.disjoint_left.1 hw0 (Finset.mem_union_right _ ha) h)
      (fun b hb e => (hpre' b hb).2 (e ▸ ha))
  have hμr : μ • r = θ • r := by
    rw [hμ, mul_smul]
    exact supp_supports (𝔸 := 𝔸) (θ • r) bd'⁻¹ fun a ha =>
      FinPerm.inv_apply_of_fixes (hbdr a ha)

  have hfixy : ∀ b ∈ y.pool.lk.dom, bd' b = b := fun b hb =>
    fta_fix_own haty hpool (Finset.mem_union_left _ hb)
  have hbdy : (bd' • y.pool).lk.val n = (bd • x.pool).lk.val n := by rw [hpeq]
  have hyheld' : ∀ e, (bd' • y.pool).lk.val n = some e → e.2.isHeld = true := fun e he =>
    hxheld e (hbdy ▸ he)
  have hyheld : ∀ e, y.pool.lk.val n = some e → e.2.isHeld = true := by
    intro e he
    have h1 : (bd' • y.pool).lk.val n = some (bd' • e) := by
      show (bd' • y.pool.lk).val n = _
      rw [fta2_smul_val_fix hfixy n, he]; rfl
    have := hyheld' _ h1
    rwa [proof_fta2_isHeld_smul] at this
  have hnpy : n ∉ y.priv := hpriv ▸ hnp
  have hpky : n ∉ y.park.2.2.1.dom := fun h => by
    obtain ⟨-, R, hR⟩ := hI.deadLk n h
    rw [hσl] at hR
    cases hR

  have hcf : CellFree n y.prod := fta_cellFree_prod hsem haty hpool hfit hlR hbdn hpky
  have hjln : Join (μ • p₀) (cell W n (μ • cl)) (μ • p) := hμℓ ▸ hjl
  have hj₁ln : Join (μ • p₀) (cell W n ((μ • cl).setHeld true)) (μ • p₁) := hμℓ ▸ hj₁l
  obtain ⟨cz, hcz, -⟩ := cell_sub (Sub.trans (Sub.of_join_right hjln) (Sub.of_join_left hjFr))
  have hczf : cz.held = false := hcf cz hcz
  set prod₁ : Part 𝔸 W Fml :=
    (y.prod.1, y.prod.2.1, y.prod.2.2.1.insert n (cz.setHeld true), y.prod.2.2.2) with hprod₁
  have hthr₁ : Join (μ • p₁) Fr prod₁ := by
    obtain ⟨xx, hxx, hxc⟩ := join_xchg hjln hjFr
    have hs' : (μ • cl).held = cz.held := by rw [hczf]; exact hh
    obtain ⟨yy, hyy, hyE⟩ := join_xchg hxx (cell_flip_part hxc hcz hs' true)
    obtain rfl := join_func hj₁ln hyy
    exact hyE

  set Hs : Finset 𝔸 := (y.pool.lk.dom \ y.priv).filter fun ℓ =>
    (y.pool.lk.val ℓ).map (fun e => e.2.isHeld) = some false with hHs
  have hshown : (shown y) = markHeld Hs (stripTok y.priv y.prod) := rfl
  have hnH : n ∉ Hs := fun h => by
    obtain ⟨e, he, hf⟩ := Option.map_eq_some_iff.1 (Finset.mem_filter.1 h).2
    rw [hyheld e he] at hf
    cases hf
  have hshc : (shown y).2.2.1.val n = some cz := by
    rw [LzSt.shown_cell_nf y hyheld hnpy, hcz]
  set a₀ : Part 𝔸 W Fml := ((shown y).1, (shown y).2.1, (shown y).2.2.1.erase n, (shown y).2.2.2) with ha₀
  have hjs : Join a₀ (cell W n cz) (shown y) := join_cell_erase hshc
  set sh₁ : Part 𝔸 W Fml := markHeld Hs (stripTok y.priv prod₁) with hsh₁
  have hjs₁ : Join a₀ (cell W n (cz.setHeld true)) sh₁ := by
    have h := cell_flip_part hjs hshc rfl true
    rw [hsh₁, hprod₁, fta2_mh_insert _ hnpy hnH, ← hshown]
    exact h

  obtain ⟨zl, hFl⟩ := haty.fitL
  obtain ⟨R₀, hR₀, hjR₀⟩ := Cfg.take_env hFl.prod
  have hnsl : Slot.lock n ∈ σl.slots.erase .env :=
    Finset.mem_erase.2 ⟨(fun h => by cases h), Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hσl)⟩
  obtain ⟨R₁, -, hjR₁⟩ := hR₀.take hnsl
  rw [Cfg.part_lock_of hσl] at hjR₁
  have hjR₁' : Join (θ • r) R₁ R₀ := hjR₁
  obtain ⟨Sx, hjS, hSz⟩ := join_assoc' hjR₀ hjR₁'
  have hcfz : CellFree n zl := by
    intro c hc
    have ha := hFl.agree.cells n
    rw [hc] at ha
    change some c = (σl.lk.val n).map _ at ha
    rw [hσl] at ha
    obtain rfl := Option.some.inj ha
    rfl
  have hcfS : CellFree n Sx := CellFree.of_sub (Sub.of_join_left hSz) hcfz
  obtain ⟨ar, har, harS⟩ := join_xchg hjs hjS
  obtain ⟨cS, hcS, -⟩ := cell_sub (Sub.of_join_right harS)
  have hsS : cz.held = cS.held := by rw [hczf, hcfS cS hcS]
  have harS₁ := cell_flip_part harS hcS hsS true
  obtain ⟨w₁, hw₁, hw₁S⟩ := join_xchg har harS₁
  obtain rfl := join_func hjs₁ hw₁

  have hrP : Disjoint (tkn (θ • r)) y.priv := by
    have h := haty.slotPriv (.lock n) (Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hσl))
    rw [Cfg.part_lock_of hσl] at h
    exact h
  have hHs : ∀ m ∈ Hs, m ∉ y.priv → ∃ c, prod₁.2.2.1.val m = some c ∧ c.held = false := by
    intro m hm hmP
    have hmn : m ≠ n := fun e => hnH (e ▸ hm)
    obtain ⟨⟨R, e⟩, he, hf⟩ := Option.map_eq_some_iff.1 (Finset.mem_filter.1 hm).2
    cases e with
    | held => cases hf
    | free r'' =>
      obtain ⟨c, hc, hcf'⟩ := hI.cpFree m R r'' he hmP
      exact ⟨c, by rw [hprod₁]; exact (FMap.val_insert_of_ne _ hmn _).trans hc, hcf'⟩
  obtain ⟨xg, hjxg, hxgS⟩ := fta2_lift hrP hHs hw₁S

  have hj'r : Join (μ • p₁) (θ • r) (μ • pa) := hμr ▸ hj'l
  have hpaFr : Join (μ • pa) Fr xg := by
    obtain ⟨v, hv, hpv⟩ := join_assoc hthr₁ hjxg
    obtain ⟨u, hu, huF⟩ := join_assoc' hpv (join_comm hv)
    obtain rfl := join_func hj'r hu
    exact huF
  set κl : (thrSigF 𝔸 Fml S).R ⟨.inr .acquire, μ • ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R Y :=
    fun r => μ • κ (μ⁻¹ • r) with hκl
  set xp : Cfg 𝔸 S W Fml Y := y.pool.setThr (μ s) (κl PUnit.unit) (μ • pa) with hxp
  have hts : Slot.thr (μ s) ∈ y.pool.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some htx)
  have hprodL : BigJoin (xp.part ((Env.liberal M sem E F).part y.env)) xp.slots xg := by
    rw [hxp, Cfg.part_setThr, Cfg.slots_setThr, Finset.insert_eq_of_mem hts]
    exact BigJoin.replace hts hFr hpaFr

  set S₁ : Part 𝔸 W Fml := (Sx.1, Sx.2.1, Sx.2.2.1.insert n (cS.setHeld true), Sx.2.2.2) with hS₁
  have hshown' : (shown ((LzSt.ftbOut y) xp xg ∅ lbl)) = S₁ := hxgS
  have hczR : cz.fml = θ • cl'.fml := by
    have hzl : zl.2.2.1.val n = some (LCell.full false (θ • cl'.fml)) := by
      have ha := hFl.agree.cells n
      change zl.2.2.1.val n = (σl.lk.val n).map _ at ha
      rw [hσl] at ha
      exact ha
    exact (cell_sub_full (Sub.trans (Sub.of_join_right hjs) (Sub.of_join_left hjR₀)) hzl).1
  have hσlk : σl.toTbl.lk.val n = some (cz.fml, .free (θ • r)) := by
    rw [hczR]; exact hσl
  have hTL : TAct sem σl.toTbl (shown y) (.acquire n (θ • r)) (σl.toTbl.lkIns n (cz.fml, .held))
      S₁ := TAct.acquire n cz (θ • r) hczf hjs hσlk hjs₁ hw₁S
  set σl' : Cfg 𝔸 S W Fml Z := σl.withTbl (σl.toTbl.lkIns n (cz.fml, .held)) with hσl'
  have hMl : Move sem σl (shown y) lbl σl' (shown ((LzSt.ftbOut y) xp xg ∅ lbl)) := by
    rw [hshown']
    exact Move.node (EAct.node trivial hTL) (Finset.disjoint_empty_left _)
  have hFl' : Fits sem σl' (shown ((LzSt.ftbOut y) xp xg ∅ lbl)) := by
    rw [hshown']
    exact TAct.fitsAt_env hTL trivial hFl

  have hbsl0 : BStep M sem y.pool (μ s) ∅ (supp (μ • r)) (.node (.acquire (μ • ℓ) (μ • r))) xp :=
    BStep.node htx NodeOf.acquire
      (TAct.acquire (T := y.pool.toTbl.lkIns (μ • ℓ) ((μ • cl).fml, .free (μ • r))) (μ • ℓ) (μ • cl)
        (μ • r) hh hjl (FMap.val_insert_self _ _ _) hj₁l hj'l)
  have hbsl : BStep M sem y.pool (μ s) ∅ (supp (θ • r))
      (.node (.acquire n (θ • r)) : MvLbl 𝔸 W Fml Y) xp := by
    have e : (MvLbl.node (.acquire (μ • ℓ) (μ • r)) : MvLbl 𝔸 W Fml Y) =
        .node (.acquire n (θ • r)) := by rw [hμℓ, hμr]
    have e2 : supp (𝔸 := 𝔸) (μ • r) = supp (𝔸 := 𝔸) (θ • r) := by rw [hμr]
    rw [← e2]
    exact e ▸ hbsl0

  have htkg : Disjoint (supp (𝔸 := 𝔸) (θ • r)) x.env.free := by
    have hTO : TakesOut pre x (θ • (MvLbl.node (.acquire ℓ r) : MvLbl 𝔸 W Fml Zr)) :=
      fun e he => ⟨hnp, hxheld e he⟩
    exact htk lbl hTO (LRel.node _)
  have hhid : Disjoint lbl.names y.env.free := by
    rw [hyenv]
    refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_singleton_left.2 fun h =>
      Finset.disjoint_left.1 hat.keyFree ?_ h, htkg⟩
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _ (FMap.mem_dom_of_eq_some hσl)))))
  have hw : Disjoint lbl.names y.wait := Finset.disjoint_of_subset_right hwait hw0
  have hNs : supp (𝔸 := 𝔸) (θ • r) ⊆ y.seen ∪ ∅ ∪ lbl.names := fun a ha =>
    Finset.mem_union_right _ (Finset.mem_union_right _ ha)
  have hpre : ∀ b ∈ pre', b.2 ∉ ∅ ∪ lbl.names := by
    intro b hb h
    rcases Finset.mem_union.1 h with h | h
    · exact Finset.notMem_empty _ h
    rcases Finset.mem_union.1 h with h | h
    · have e := Finset.mem_singleton.1 h
      exact haty.proph.seen b hb (by rw [e, ← hμℓ]; exact hseen)
    · exact (hpre' b hb).2 h
  have htk' : Disjoint (tkn xg) y.env.free := by
    have e1 : tkn prod₁ = tkn y.prod := by
      rw [tkn_join hthr₁, tkn_join hjFr, tkn_join hj₁ln, tkn_join hjln, tkn_cell, tkn_cell]
    rw [tkn_join hjxg, e1, hyenv]
    exact Finset.disjoint_union_left.2 ⟨hyenv ▸ haty.tkFree,
      Finset.disjoint_of_subset_left (tkn_subset_supp _) htkg⟩

  have hMv0 : Move sem σr ga (.node (.acquire ℓ r))
      (σr.withTbl (σr.toTbl.lkIns ℓ (cl'.fml, .held))) ga' :=
    Move.node (EAct.node hpl (TAct.acquire ℓ cl' r hh' hjR hlR hj₁R hjrR)) hnew
  have hmvR : (sys M sem (Env.goOn M sem E F d)).move (D, σr, (ρ, ga, o)) acc
      (D ∪ supp r ∪ supp (𝔸 := 𝔸) z.1, σr.withTbl (σr.toTbl.lkIns ℓ (cl'.fml, .held)),
        (ρ.setThr s (κ PUnit.unit) pa, ga', o)) :=
    EMove.mk hfit (Or.inl ⟨RsThr.thr (LRel.node _) hb, hacc⟩) hMv0 hF hB

  have hbs : BStep M sem ρ s ∅ (supp r) (.node (.acquire ℓ r)) (ρ.setThr s (κ PUnit.unit) pa) :=
    BStep.node hs NodeOf.acquire (TAct.acquire (T := T₀) ℓ cl r hh hj hlT hj₁ hj')
  obtain ⟨s₀, hs₀D, hs₀σ, hs₀q, hs₀θ⟩ := hat.names
  have hs₀ρ : Supports (↑s₀ : Set 𝔸) ρ := fun π hπ =>
    congrArg (fun q : (Env.goOn M sem E F d).Q => q.1) (hs₀q π hπ)
  have hs₀o : Supports (↑s₀ : Set 𝔸) o := fun π hπ =>
    congrArg (fun q : (Env.goOn M sem E F d).Q => q.2.2) (hs₀q π hπ)
  obtain ⟨hℓs₀, hRs₀, hes₀⟩ := Tbl.supports_lk (Cfg.supports_tbl hs₀σ) hlR
  have hrs₀ : Supports (↑s₀ : Set 𝔸) r := fun π hπ => by
    have h := hes₀ π hπ
    rw [LockE.smul_free] at h
    exact LockE.free.inj h
  have hsr : supp r ⊆ s₀ := supp_subset hrs₀
  obtain ⟨hρ's, -⟩ := BStep.supports hW H.back.pers H.back.noInv hbs hs₀ρ
  have hgiv : (MvLbl.node (Lbl.acquire ℓ r) : MvLbl 𝔸 W Fml Y).given = supp r := rfl
  rw [hgiv, Finset.union_empty, Finset.union_eq_left.2 hsr] at hρ's
  have hσ's : Supports (↑s₀ : Set 𝔸) (σr.withTbl (σr.toTbl.lkIns ℓ (cl'.fml, .held))) :=
    Cfg.supports_withTbl hs₀σ (Tbl.supports_lkIns (Cfg.supports_tbl hs₀σ) hℓs₀
      (fun π hπ => by
        show (π • cl'.fml, π • LockE.held) = (cl'.fml, LockE.held)
        rw [((supp_supports (𝔸 := 𝔸) cl'.fml).mono (Finset.coe_subset.2 hRs₀)) π hπ]; rfl))
  have hgas : Supports (↑s₀ : Set 𝔸) ga' := Cfg.supports_prod hρ's (lib_part_supports hs₀o) hbj
  have hnames : ∃ s₁ : Finset 𝔸, s₁ ⊆ D ∪ supp r ∪ supp (𝔸 := 𝔸) z.1 ∧
      Supports (↑s₁ : Set 𝔸) (σr.withTbl (σr.toTbl.lkIns ℓ (cl'.fml, .held))) ∧
      Supports (↑s₁ : Set 𝔸)
        ((ρ.setThr s (κ PUnit.unit) pa, ga', o) : (Env.goOn M sem E F d).Q) ∧
      ∀ a ∈ s₁, θ a ∈ Dl ∪ supp (𝔸 := 𝔸) (θ • r) ∪ supp (𝔸 := 𝔸) zl.1 :=
    ⟨s₀, hs₀D.trans (Finset.subset_union_left.trans Finset.subset_union_left), hσ's,
      fun π hπ => Prod.ext (hρ's π hπ) (Prod.ext (hgas π hπ) (hs₀o π hπ)),
      fun b hb => Finset.mem_union_left _ (Finset.mem_union_left _ (hs₀θ b hb))⟩
  have hround : RoundPool τz (θ • σr.withTbl (σr.toTbl.lkIns ℓ (cl'.fml, .held))) σl' :=
    ⟨haty.round.pool, haty.round.out, haty.round.tok, haty.round.rest⟩

  have hbdμs : bd' (μ s) = θ s := by rw [← FinPerm.mul_apply, hbdμ]
  have he2 : bd' • ((κl PUnit.unit : Tree (thrSigF 𝔸 Fml S).R Y), μ • pa)
      = θ • (κ PUnit.unit, pa) := by
    have h : θ • ((κ PUnit.unit, pa) : Tree (thrSigF 𝔸 Fml S).R Y × Part 𝔸 W Fml) =
        bd' • (μ • (κ PUnit.unit, pa)) := by rw [smul_smul, hbdμ]
    rw [h]
    rfl
  have hrest : BackPool bd' σl' ((LzSt.ftbOut y) xp xg ∅ lbl) (θ • ρ.setThr s (κ PUnit.unit) pa) := by
    refine ⟨?_, haty.rest.tok, haty.rest.out, haty.rest.rest⟩
    show θ • (ρ.pool.insert s (κ PUnit.unit, pa)) =
      bd' • (y.pool.pool.insert (μ s) (κl PUnit.unit, μ • pa))
    rw [FMap.smul_insert, FMap.smul_insert, hpl', hbdμs, he2]

  have htbl : BackTbl bd' ∅ σl' ((LzSt.ftbOut y) xp xg ∅ lbl)
      ((θ • ρ.setThr s (κ PUnit.unit) pa).withTbl
        (θ • σr.withTbl (σr.toTbl.lkIns ℓ (cl'.fml, .held))).toTbl) := by
    refine ⟨fun m => ?_, fun m => ?_⟩
    · have hc' : (bd' • ((LzSt.ftbOut y) xp xg ∅ lbl).pool).lk.val m = (bd' • y.pool).lk.val m := rfl
      rw [hc']
      by_cases hm : m = n
      · subst hm
        have hL : ((θ • ρ.setThr s (κ PUnit.unit) pa).withTbl
            (θ • σr.withTbl (σr.toTbl.lkIns ℓ (cl'.fml, .held))).toTbl).lk.val (θ ℓ) =
            some (cz.fml, LockE.held) := by
          show (θ • (σr.toTbl.lkIns ℓ (cl'.fml, .held))).lk.val (θ ℓ) = _
          rw [Tbl.smul_lkIns]
          show ((θ • σr.toTbl).lk.insert (θ ℓ) (θ • (cl'.fml, LockE.held))).val (θ ℓ) = _
          rw [FMap.val_insert_self, hczR]
          rfl
        have hR : σl'.lk.val (θ ℓ) = some (cz.fml, LockE.held) := FMap.val_insert_self _ _ _
        rw [hL]
        cases hc : (bd' • y.pool).lk.val (θ ℓ) with
        | none =>
          simp only
          rw [ite_eq_right (by rintro (h | h); exacts [Finset.notMem_empty _ h, hpky h]), hR]
        | some e =>
          simp only
          rw [ite_eq_right (by rintro (h | h); exacts [hnpy h, by rw [hyheld' e hc] at h; cases h]), hR]
      · have hL : ((θ • ρ.setThr s (κ PUnit.unit) pa).withTbl
            (θ • σr.withTbl (σr.toTbl.lkIns ℓ (cl'.fml, .held))).toTbl).lk.val m =
            ((θ • ρ).withTbl (θ • σr).toTbl).lk.val m := by
          show (θ • (σr.toTbl.lkIns ℓ (cl'.fml, .held))).lk.val m = (θ • σr.toTbl).lk.val m
          rw [Tbl.smul_lkIns]
          exact FMap.val_insert_of_ne _ hm _
        have e1 : σl'.lk.val m = σl.lk.val m := FMap.val_insert_of_ne _ hm _
        rw [hL, haty.tbl.lk m, e1]
    · show (θ • (σr.toTbl.lkIns ℓ (cl'.fml, .held))).th.val m = _
      rw [Tbl.smul_lkIns]
      exact haty.tbl.th m
  exact fwdThr_out_skelV H haty hat.toFwdAtW (hyx.imp id fun h => ⟨h, rfl⟩) hsh2
    (fun b hb => (hpre' b hb).1) (fun _ _ => rfl)
    hpool hmvR hacc hFl (LRel.node _) hbsl rfl (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    hprodL hhid hw hNs hMl hFl' (Finset.disjoint_empty_left _) hnames hround hpre hrest htbl
    haty.restTbl ho hbj htk' (hkp hpool) (ho' (hkp hpool)) hF
    (shD_setThr_of (σ := y.pool) haty.cpShare (fun m _ _ _ _ hc => by
      rw [Cfg.part_thr_of htx] at hc
      exact shD_acq_cells hjl hj₁l hj'l m (Or.inl hc)) _)

theorem proof_ftaOutOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FtaOutOk M sem E own G Rs F τz d Jr :=
  fun H θ pre gh x D σr σr' q q' B N ℓ r l₀ z l acc hC =>
    proof_fta2_out E own G Rs F τz d Jr H θ pre gh x D σr σr' q q' B N ℓ r l₀ z l acc ⟨hC.1, hC.2.1⟩

theorem proof_ftaBindOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FtaBindOk M sem E own G Rs F τz d Jr :=
  fun H θ pre gh x D σr σr' q q' B N ℓ r l₀ z l acc hC =>
    proof_fta2_out E own G Rs F τz d Jr H θ pre gh x D σr σr' q q' B N ℓ r l₀ z l acc ⟨hC.1, hC.2.1⟩

theorem proof_fwdThrAcquireOk' (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FwdThrAcquireOk M sem E own G Rs F τz d Jr :=
  fwdThrAcquireOk E own G Rs F τz d Jr (ftaCopyOk E own G Rs F τz d Jr)
    (proof_ftaOutOk E own G Rs F τz d Jr) (proof_ftaBindOk E own G Rs F τz d Jr)

end

end SSA.V76b54c82.SC.Pool
