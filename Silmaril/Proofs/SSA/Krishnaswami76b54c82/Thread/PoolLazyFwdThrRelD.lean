module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdFlush.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrRelC.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdThrRelD
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt markHeld stripTok)
open _root_.SSA.V13afee2b.SC.Pool (ftrN ftrPart ftr_cell_unheld)
open _root_.SSA.V2a3fbcd1.SC.Pool (BackPool LzSt bdPerm lib_part_supports tkn tkn_subset_of_join)
open _root_.SSA.V35c1ddb8.SC.Pool (BackTbl tkn_subset_of_supports)
open _root_.SSA.V6807f849.SC.Pool (FMap.smul_val_fixed stripTok_eq_of_disjoint stripTok_join tkn_cell)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn RoundPool)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)
open _root_.SSA.Vf0941925.SC.Pool (LzSt.ftbOut)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_ftr2_markHeld_join {H : Finset 𝔸} {a e b : Part 𝔸 W Fml} (h : Join a e b)
    (he : Disjoint e.2.2.1.dom H) : Join (markHeld H a) e (markHeld H b) := by
  obtain ⟨j1, j2, j3, j4⟩ := part_join_iff.1 h
  refine part_join_iff.2 ⟨j1, j2, FMap.join_iff.2 fun k => ?_, j4⟩
  show OJoin ((a.2.2.1.mapOn H fun c => c.setHeld true).val k) (e.2.2.1.val k)
    ((b.2.2.1.mapOn H fun c => c.setHeld true).val k)
  simp only [FMap.mapOn]
  by_cases hk : k ∈ H
  · have hen : e.2.2.1.val k = none := FMap.val_eq_none fun hm => Finset.disjoint_left.1 he hm hk
    rw [ite_eq_left hk, ite_eq_left hk, hen, FMap.join_val_right_none j3 hen]
    exact OJoin.none_right_iff.2 rfl
  · rw [ite_eq_right hk, ite_eq_right hk]
    exact FMap.join_iff.1 j3 k

theorem proof_ftr2_shown_join {H P : Finset 𝔸} {a e b : Part 𝔸 W Fml} (h : Join a e b)
    (hP : Disjoint (tkn e) P) (hH : Disjoint e.2.2.1.dom H) :
    Join (markHeld H (stripTok P a)) e (markHeld H (stripTok P b)) := by
  have h1 := stripTok_join (P := P) h
  rw [stripTok_eq_of_disjoint hP] at h1
  exact proof_ftr2_markHeld_join h1 hH

theorem proof_ftrOutOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FtrOutOk M sem E own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' q q' B N ℓ r l₀ z l acc hC hat hfit hl hb hacc hMv hF hB _hst hJ ho
    hkp ho'
  obtain ⟨hp, hnone, hcl, hdis⟩ := hC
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
  have hMv1 := hMv
  cases hMv1 with
  | node hE hnew =>
  cases hE with
  | node hpl hT =>
  cases hT with
  | release _ cl' _ hh' hjg hlk' hpR' hjg0 hjg1 =>
  rename_i s p p' T₀ κ p₀ p₁ g₀ g₁
  have hW := H.back.w1
  have hsem := H.back.semEq
  obtain ⟨Dl, σl, ql⟩ := l
  have hql : ql = Sum.inl x := hat.st
  subst hql
  obtain ⟨zl, hFl⟩ := hat.fitL
  have hpool : ρ.pool ≠ FMap.empty := fun h => by
    have hm := FMap.mem_dom_of_eq_some hs
    rw [h] at hm
    simp [FMap.empty] at hm
  obtain ⟨-, hI⟩ := hat.ftb_inv hpool
  have hprodx : BigJoin (x.pool.part ((Env.liberal M sem E F).part x.env)) x.pool.slots x.prod :=
    hI.prodOk
  set bd : FinPerm 𝔸 := bdPerm pre with hbd
  set μ : FinPerm 𝔸 := bd⁻¹ * θ with hμ
  have hbdμ : bd * μ = θ := by rw [hμ, mul_inv_cancel_left]
  set n : 𝔸 := ftrN θ pre ℓ with hn
  set rl : Part 𝔸 W Fml := ftrPart θ pre r with hrl
  have hrlμ : rl = μ • r := rfl
  have hμℓ : μ ℓ = n := by rw [hμ, FinPerm.mul_apply]; rfl
  have hpl0 : bd • x.pool.pool = θ • ρ.pool := hat.rest.pool.symm
  have hxpool : x.pool.pool = μ • ρ.pool := by rw [hμ, mul_smul, ← hpl0, inv_smul_smul]
  set κl : (thrSigF 𝔸 Fml S).R ⟨.inr .release, n⟩ → Tree (thrSigF 𝔸 Fml S).R Y :=
    fun r => μ • κ (μ⁻¹ • r) with hκl
  have htx : x.pool.pool.val (μ s) = some (Tree.node ⟨Sum.inr ThrKind.release, n⟩ κl, μ • p) := by
    rw [hxpool, ← hμℓ]; exact Cfg.pool_smul_node μ hs

  have hjμ : Join (μ • p₀) (cell W n (μ • cl)) (μ • p) := by
    have := NomSepAlg.join_smul μ hj
    rwa [smul_cell, hμℓ] at this
  have hj0μ : Join rl (μ • p₁) (μ • p₀) := NomSepAlg.join_smul μ hj0
  have hj1μ : Join (μ • p₁) (cell W n ((μ • cl).setHeld false)) (μ • p') := by
    have := NomSepAlg.join_smul μ hj1
    rwa [smul_cell, hμℓ] at this
  have hhμ : (μ • cl).held = true := hh
  obtain ⟨Rx, hRx, hpx⟩ := Cfg.take_thr hprodx htx

  obtain ⟨V, hV, hcV⟩ := join_assoc (join_comm hjμ) hpx
  obtain ⟨U, hU, hrU⟩ := join_assoc hj0μ hV
  have hsubc : Sub (cell W n (μ • cl)) x.prod := Sub.of_join_left hcV
  obtain ⟨cz, hcz, hczc⟩ := cell_sub hsubc
  have hczh : cz.held = true := by
    rcases hczc with rfl | ⟨c₀, hc₀⟩
    · exact hhμ
    · rw [(LCell.cjoin_iff.1 hc₀).2.2.2.2, hhμ, Bool.or_true]
  have hflip := ftr_cell_unheld (join_comm hcV) hhμ hcz
  set Kz : Part 𝔸 W Fml :=
    (x.prod.1, x.prod.2.1, x.prod.2.2.1.insert n (cz.setHeld false), x.prod.2.2.2) with hKz
  obtain ⟨xg, hUx, hrx⟩ := join_assoc hrU hflip

  set xp : Cfg 𝔸 S W Fml Y := x.pool.setThr (μ s) (κl PUnit.unit) (μ • p') with hxp
  have hpxg : Join (μ • p') Rx xg := by
    obtain ⟨bc, hbc, hRbc⟩ := join_assoc (join_comm hU) hUx
    obtain rfl : bc = μ • p' := join_func hbc hj1μ
    exact join_comm hRbc
  have hts : Slot.thr (μ s) ∈ x.pool.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some htx)
  have hprod : BigJoin (xp.part ((Env.liberal M sem E F).part x.env)) xp.slots xg := by
    rw [hxp, Cfg.part_setThr, Cfg.slots_setThr, Finset.insert_eq_of_mem hts]
    exact BigJoin.replace hts hRx hpxg

  have hnx : n ∈ tkn x.prod := by
    simp [tkn, FMap.mem_dom_of_eq_some hcz]
  have hnw : n ∉ x.wait := fun h => Finset.disjoint_left.1 hI.tkWait hnx h
  have hns : n ∈ x.seen := tkn_subset_of_supports hI.seenProd hnx
  have hbdn : bd n = n := hat.proph.fix hns hnw
  have hθℓ : θ ℓ = n := by
    have : bd n = θ ℓ := by rw [hn, ftrN, FinPerm.apply_inv_self]
    rw [← this, hbdn]
  have hsuppProd : supp (𝔸 := 𝔸) x.prod ⊆ x.seen := supp_subset hI.seenProd
  have hsupprl : supp (𝔸 := 𝔸) rl ⊆ x.seen := by
    have h1 : supp (𝔸 := 𝔸) V = supp (𝔸 := 𝔸) rl ∪ supp (𝔸 := 𝔸) U := part_W1 hW _ _ _ hrU
    have h2 : supp (𝔸 := 𝔸) x.prod = supp (𝔸 := 𝔸) (cell W n (μ • cl)) ∪ supp (𝔸 := 𝔸) V :=
      part_W1 hW _ _ _ hcV
    intro a ha
    apply hsuppProd
    rw [h2, h1]
    exact Finset.mem_union_right _ (Finset.mem_union_left _ ha)

  set lbl : MvLbl 𝔸 W Fml Z := .node (.release n rl) with hlbl
  have hnmL : (Lbl.release n rl : SSA.Pool.Lbl 𝔸 W Fml).names = {n} ∪ supp (𝔸 := 𝔸) rl := rfl
  have hcl1 : Disjoint (Lbl.release n rl : SSA.Pool.Lbl 𝔸 W Fml).names (x.wait ∪ x.env.free) := by
    by_contra h
    exact hcl (Or.inl h)
  have hnames_l : lbl.names = {n} ∪ supp (𝔸 := 𝔸) rl := rfl
  have hhid : Disjoint lbl.names x.env.free := by
    rw [hnames_l, ← hnmL]
    exact Finset.disjoint_of_subset_right Finset.subset_union_right hcl1
  have hwt : Disjoint lbl.names x.wait := by
    rw [hnames_l, ← hnmL]
    exact Finset.disjoint_of_subset_right Finset.subset_union_left hcl1
  have hrlfix : bd • rl = rl := by
    refine supp_supports rl bd fun a ha => hat.proph.fix (hsupprl ha) fun hw => ?_
    exact Finset.disjoint_left.1 hwt (by rw [hnames_l]; exact Finset.mem_union_right _ ha) hw
  have hθr : θ • r = rl := by
    rw [← hbdμ, mul_smul, ← hrlμ, hrlfix]

  have hL : ((θ • ρ).withTbl (θ • σr).toTbl).lk.val n = some (θ • cl'.fml, LockE.held) := by
    show (θ • σr.lk).val n = _
    rw [← hθℓ]; exact FMap.smul_val_of_some θ hlk'
  obtain ⟨hσl, hheld, hpark⟩ := ftr2_tbl_at hat.tbl hbdn hp hL
  have hcfml : (μ • cl).fml = θ • cl'.fml := ftr2_fml_shown hFl hσl hp hheld hsubc

  set Hf : Finset 𝔸 := (x.pool.lk.dom \ x.priv).filter fun ℓ =>
    (x.pool.lk.val ℓ).map (fun e => e.2.isHeld) = some false with hHf
  have hnHf : n ∉ Hf := fun h => by
    have := (Finset.mem_sdiff.1 (Finset.mem_filter.1 h).1).1
    rw [FMap.mem_dom_iff] at this
    obtain ⟨e, he⟩ := this
    rw [hnone] at he
    cases he
  have hcellP : Disjoint (tkn (cell W n (μ • cl))) x.priv := by
    rw [tkn_cell]; exact Finset.disjoint_singleton_left.2 hp
  have hcellH : ∀ c : LCell Fml, Disjoint (cell W n c).2.2.1.dom Hf := fun c => by
    show Disjoint (FMap.single n c).dom Hf
    rw [FMap.dom_single]; exact Finset.disjoint_singleton_left.2 hnHf
  have hrlH : Disjoint rl.2.2.1.dom Hf := by
    refine Finset.disjoint_left.2 fun a ha haH => ?_
    obtain ⟨hmem, hfree⟩ := Finset.mem_filter.1 haH
    obtain ⟨hdom, hap⟩ := Finset.mem_sdiff.1 hmem
    obtain ⟨e, he⟩ := FMap.mem_dom_iff.1 hdom
    rw [he] at hfree
    obtain ⟨R', e'⟩ := e
    cases e' with
    | held => cases hfree
    | free p'' => exact hcl (Or.inr ⟨a, ha, hap, Or.inr ⟨R', p'', he⟩⟩)
  set f : Part 𝔸 W Fml → Part 𝔸 W Fml := fun g => markHeld Hf (stripTok x.priv g) with hf
  have hsh0 : (shown x) = f x.prod := rfl
  set x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) := (LzSt.ftbOut x) xp xg ∅ lbl with hx'
  have hsh1 : (shown x') = f xg := rfl
  have hA : Join (f V) (cell W n (μ • cl)) (shown x) :=
    proof_ftr2_shown_join (join_comm hcV) hcellP (hcellH _)
  have hB' : Join rl (f U) (f V) :=
    join_comm (proof_ftr2_shown_join (join_comm hrU) hdis hrlH)
  have hC' : Join (f U) (cell W n ((μ • cl).setHeld false)) (shown x') := by
    refine proof_ftr2_shown_join hUx ?_ (hcellH _)
    rw [tkn_cell]; exact Finset.disjoint_singleton_left.2 hp
  have hrsem : rl ∈ sem (μ • cl).fml := by
    rw [hcfml, ← hθr]; exact hsem θ _ _ hpR'
  have hσlT : σl.toTbl.lk.val n = some ((μ • cl).fml, .held) := by
    rw [hcfml]; exact hσl
  have hTL : TAct sem σl.toTbl (shown x) (.release n rl)
      (σl.toTbl.lkIns n ((μ • cl).fml, .free rl)) (shown x') :=
    TAct.release n (μ • cl) rl hhμ hA hσlT hrsem hB' hC'
  set σl' : Cfg 𝔸 S W Fml Z := σl.withTbl (σl.toTbl.lkIns n ((μ • cl).fml, .free rl)) with hσl'
  have hMl : Move sem σl (shown x) lbl σl' (shown x') :=
    Move.node (EAct.node trivial hTL) (Finset.disjoint_empty_left _)
  have hFl' : Fits sem σl' (shown x') := TAct.fitsAt_env hTL trivial hFl

  have hbsl : BStep M sem x.pool (μ s) ∅ ∅ (.node (.release n rl)) xp :=
    BStep.node htx NodeOf.release
      (TAct.release (T := x.pool.toTbl.lkIns n ((μ • cl).fml, .held)) n (μ • cl) rl hhμ hjμ
        (FMap.val_insert_self _ _ _) (by rw [hcfml, ← hθr]; exact hsem θ _ _ hpR') hj0μ hj1μ)

  have hmvR : (sys M sem (Env.goOn M sem E F d)).move (D, σr, (ρ, ga, o)) acc
      (D ∪ ∅ ∪ supp (𝔸 := 𝔸) z.1, σr.withTbl (σr.toTbl.lkIns ℓ (cl'.fml, .free r)),
        (ρ.setThr s (κ PUnit.unit) p', ga', o)) :=
    EMove.mk hfit (Or.inl ⟨RsThr.thr (LRel.node _) hb, hacc⟩) hMv hF hB

  have hbs : BStep M sem ρ s ∅ ∅ (.node (.release ℓ r)) (ρ.setThr s (κ PUnit.unit) p') :=
    BStep.node hs NodeOf.release (TAct.release ℓ cl r hh hj hlk0 hpR hj0 hj1)
  obtain ⟨s₀, hs₀D, hs₀σ, hs₀q, hs₀θ⟩ := hat.names
  have hs₀ρ : Supports (↑s₀ : Set 𝔸) ρ := fun π hπ =>
    congrArg (fun q : (Env.goOn M sem E F d).Q => q.1) (hs₀q π hπ)
  have hs₀o : Supports (↑s₀ : Set 𝔸) o := fun π hπ =>
    congrArg (fun q : (Env.goOn M sem E F d).Q => q.2.2) (hs₀q π hπ)
  obtain ⟨hρ's, hl₀s⟩ := BStep.supports hW H.back.pers H.back.noInv hbs hs₀ρ
  have hgiv : (MvLbl.node (Lbl.release ℓ r) : MvLbl 𝔸 W Fml Y).given = ∅ := rfl
  rw [hgiv, Finset.union_empty, Finset.union_empty] at hρ's hl₀s
  have hσ's : Supports (↑s₀ : Set 𝔸) (σr.withTbl (σr.toTbl.lkIns ℓ (cl'.fml, .free r))) :=
    hMv.supports hs₀σ (by have h := MvLbl.supports_iff.1 hl₀s; exact h)
  have hgas : Supports (↑s₀ : Set 𝔸) ga' :=
    Cfg.supports_prod hρ's (lib_part_supports hs₀o) hbj
  have hq's : Supports (↑s₀ : Set 𝔸)
      ((ρ.setThr s (κ PUnit.unit) p', ga', o) : (Env.goOn M sem E F d).Q) := fun π hπ =>
    Prod.ext (hρ's π hπ) (Prod.ext (hgas π hπ) (hs₀o π hπ))
  have hnames : ∃ s' : Finset 𝔸, s' ⊆ D ∪ ∅ ∪ supp (𝔸 := 𝔸) z.1 ∧
      Supports (↑s' : Set 𝔸) (σr.withTbl (σr.toTbl.lkIns ℓ (cl'.fml, .free r))) ∧
      Supports (↑s' : Set 𝔸)
        ((ρ.setThr s (κ PUnit.unit) p', ga', o) : (Env.goOn M sem E F d).Q) ∧
      ∀ b ∈ s', θ b ∈ Dl ∪ ∅ ∪ supp (𝔸 := 𝔸) zl.1 :=
    ⟨s₀, hs₀D.trans (Finset.subset_union_left.trans Finset.subset_union_left), hσ's, hq's,
      fun b hb => Finset.mem_union_left _ (Finset.mem_union_left _ (hs₀θ b hb))⟩

  have hround : RoundPool τz (θ • σr.withTbl (σr.toTbl.lkIns ℓ (cl'.fml, .free r))) σl' :=
    ⟨hat.round.pool, hat.round.out, hat.round.tok, hat.round.rest⟩
  have hpre : ∀ b ∈ pre, b.2 ∉ ∅ ∪ lbl.names := by
    intro b hb h
    rw [Finset.empty_union, hnames_l] at h
    rcases Finset.mem_union.1 h with h | h
    · exact hat.proph.seen b hb (by rw [Finset.mem_singleton.1 h]; exact hns)
    · exact hat.proph.seen b hb (hsupprl h)
  have hbdμs : bd (μ s) = θ s := by rw [← FinPerm.mul_apply, hbdμ]
  have he2 : bd • ((κl PUnit.unit : Tree (thrSigF 𝔸 Fml S).R Y), μ • p') =
      θ • (κ PUnit.unit, p') := by
    show (bd • (μ • κ PUnit.unit), bd • (μ • p')) = (θ • κ PUnit.unit, θ • p')
    rw [smul_smul, smul_smul, hbdμ]
  have hrest : BackPool bd σl' x' (θ • ρ.setThr s (κ PUnit.unit) p') := by
    refine ⟨?_, hat.rest.tok, hat.rest.out, hat.rest.rest⟩
    show θ • (ρ.pool.insert s (κ PUnit.unit, p')) =
      bd • (x.pool.pool.insert (μ s) (κl PUnit.unit, μ • p'))
    rw [FMap.smul_insert, FMap.smul_insert, hpl0, hbdμs, he2]
  have htbl : BackTbl bd ∅ σl' x'
      ((θ • ρ.setThr s (κ PUnit.unit) p').withTbl
        (θ • σr.withTbl (σr.toTbl.lkIns ℓ (cl'.fml, .free r))).toTbl) := by
    refine ⟨fun m => ?_, fun m => hat.tbl.th m⟩
    have hreal : ((θ • ρ.setThr s (κ PUnit.unit) p').withTbl
        (θ • σr.withTbl (σr.toTbl.lkIns ℓ (cl'.fml, .free r))).toTbl).lk =
        (θ • σr.toTbl).lk.insert n (θ • (cl'.fml, LockE.free r)) := by
      show (θ • (σr.toTbl.lkIns ℓ (cl'.fml, .free r))).lk = _
      rw [Tbl.smul_lkIns, hθℓ]
      rfl
    rw [hreal]
    by_cases hm : m = n
    · subst hm
      rw [FMap.val_insert_self]
      show _ = match (bd • x.pool).lk.val n with
        | some e => if n ∈ x.priv ∨ e.2.isHeld = false then some e else σl'.lk.val n
        | none => if n ∈ (∅ : Finset 𝔸) ∨ n ∈ x.park.2.2.1.dom then none else σl'.lk.val n
      rw [show (bd • x.pool).lk.val n = (x.pool.lk.val n).map (fun e => bd • e) from
        FMap.smul_val_fixed hbdn x.pool.lk, hnone]
      simp only [Option.map_none]
      have hnc : ¬ (n ∈ (∅ : Finset 𝔸) ∨ n ∈ x.park.2.2.1.dom) := by
        rintro (h | h)
        · exact Finset.notMem_empty _ h
        · exact hpark hnone h
      rw [ite_eq_right hnc]
      show _ = (σl.toTbl.lk.insert n ((μ • cl).fml, .free rl)).val n
      rw [FMap.val_insert_self, hcfml, ← hθr]
      rfl
    · rw [FMap.val_insert_of_ne _ hm]
      have h1 := hat.tbl.lk m
      have h2 : σl'.lk.val m = σl.lk.val m := by
        show (σl.toTbl.lk.insert n _).val m = _
        rw [FMap.val_insert_of_ne _ hm]
      rw [h2]
      exact h1
  have htk : Disjoint (tkn xg) x.env.free := by
    refine hat.tkFree.mono_left fun a ha => ?_
    have h1 : a ∈ tkn Kz := tkn_subset_of_join (join_comm hrx) ha
    have h2 : tkn Kz = tkn x.prod := by
      simp only [tkn, Kz, FMap.dom_insert, Finset.insert_eq_of_mem (FMap.mem_dom_of_eq_some hcz)]
    rwa [h2] at h1

  have hcpShare := shC_setThr_free (c := κl PUnit.unit) ((Env.liberal M sem E F).part x.env)
    hat.cpShare fun ℓ₁ R₁ r₁ hl hpv hc => by
      rw [Cfg.part_thr_of htx] at hc
      have hℓn : ℓ₁ ≠ n := fun e => by rw [e, hnone] at hl; cases hl
      rcases shC_join_split hjμ hc with h0 | h0
      · rcases shC_join_split hj0μ h0 with h1 | h1
        · exfalso
          obtain ⟨c₁, hc₁⟩ := Option.isSome_iff_exists.1 h1
          exact hcl (Or.inr ⟨ℓ₁, FMap.mem_dom_of_eq_some hc₁, hpv, Or.inr ⟨R₁, r₁, hl⟩⟩)
        · exact shC_join_left hj1μ h1
      · simp [cell, FMap.val_single_of_ne hℓn] at h0
  refine fwdMoveTo_of_W (fwdFlushOk E own G Rs F τz d Jr) H ?_
  exact fwdThr_out_skelW H hat.toFwdAtW (fun _ _ => rfl) hpool hmvR hacc hFl (LRel.node _)
    hbsl rfl (fun ℓ₁ r₁ h => by
      have : ℓ₁ = n := by cases h; rfl
      rw [this]; exact hnone)
    (fun _ _ h => by cases h) hprod hhid hwt (Finset.empty_subset _) hMl hFl'
    (Finset.disjoint_empty_left _) hnames hround hpre hrest htbl hat.restTbl ho hbj htk
    (hkp hpool) (ho' (hkp hpool)) hF hcpShare

end

end SSA.V76b54c82.SC.Pool
