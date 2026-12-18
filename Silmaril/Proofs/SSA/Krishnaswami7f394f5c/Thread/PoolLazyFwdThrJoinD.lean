module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrJoinC.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdBind.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdFlush.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdThrJoinC.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdThrOutV.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdThrJoinD
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal)
open _root_.SSA.V13afee2b.SC.Pool (ftd_shown_hdl)
open _root_.SSA.V15c66f83.SC.Pool (BackPool.of_th_dom SelTh backTbl_th)
open _root_.SSA.V2a3fbcd1.SC.Pool (BackPool bdPerm bdPerm_apply_of lib_part_supports tkn
  tkn_subset_of_join)
open _root_.SSA.V35c1ddb8.SC.Pool (BackTbl tkn_subset_of_supports)
open _root_.SSA.V6807f849.SC.Pool (sub_of_slot tkn_join)
open _root_.SSA.V76b54c82.SC.Pool (ftj2_notMem ftj2_prod_join ftj2_shown_unjoin shD_joinT_cells)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vf0941925.SC.Pool (LzSt.ftbOut)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_ftj2_out (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FtjAt M sem E own G Rs F τz d Jr fun θ pre x a _ =>
      x.pool.th.val ((bdPerm pre)⁻¹ (θ a)) = none := by
  intro H θ pre gh x D σr σr' q q' B N a pq z l acc hC hat hfit hb hacc hMv hF hB htk _hst hJ ho
    hkp ho'
  obtain ⟨ρ, ga, o⟩ := q
  obtain ⟨ρ', ga', o'⟩ := q'
  have hb0 := hb
  cases hb0 with
  | mk hbs hbj =>
  cases hbs with
  | node hs hn hT =>
  cases hn with
  | join =>
  cases hT with
  | join _ Q₀ _ hj0 hth0 hj0' =>
  have hMv0 := hMv
  cases hMv with
  | node hE hnew =>
  cases hE with
  | node hplain hTr =>
  cases hTr with
  | join _ Q₁ _ hj1 hth1 hj1' =>
  rename_i s pp pp' T₀ κ p₀ g₀
  have hW := H.back.w1
  obtain ⟨Dl, σl, ql⟩ := l
  have hql : ql = Sum.inl x := hat.st
  subst hql
  have hpool : ρ.pool ≠ FMap.empty := fun h => by
    have hm := FMap.mem_dom_of_eq_some hs
    rw [h] at hm
    simp [FMap.empty] at hm
  obtain ⟨-, hI⟩ := hat.ftb_inv hpool

  have hQ : Q₀ = Q₁ := by
    have hsub : Sub pp ga := by
      have h := sub_of_slot hat.prodR (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some hs))
      rwa [Cfg.part_thr_of hs] at h
    have e0 := hdl_sub ((Sub.of_join_right hj0).trans hsub)
    have e1 := hdl_sub (Sub.of_join_right hj1)
    exact congrArg Excl.val (Option.some.inj (e0.symm.trans e1))
  subst hQ

  obtain ⟨-, -, hmemx, -, hθax⟩ := ftj2_thr hat.toFwdAtW hI hs hj0
  have hmemx' : θ a ∈ tkn x.prod := by rw [hθax]; exact hmemx
  have hCx : θ a ∉ (bdPerm pre • x.pool).th.dom := ftj2_notMem hC
  obtain ⟨hσl, -⟩ := ftj2_tbl hat.toFwdAtW hth1 hCx
  have hσth := (Tbl.supports_iff.1 (Cfg.supports_tbl hat.knownL.pool)).2
  have hpqD : Supports (↑Dl : Set 𝔸) (θ • pq) := fun π hπ => by
    have h1 := congrArg Prod.snd (FMap.supports_val hσth hσl π hπ)
    change ThrE.stopped (π • θ • pq) = ThrE.stopped (θ • pq) at h1
    exact ThrE.stopped.inj h1
  obtain ⟨sc, hsc, hscd⟩ := hI.conf
  have hpqW : Disjoint (supp (𝔸 := 𝔸) (θ • pq)) x.wait := by
    have h1 : Supports (↑sc : Set 𝔸) (θ • pq) := fun π hπ => by
      have h2 := congrArg Prod.snd (FMap.supports_val
        (Tbl.supports_iff.1 (Cfg.supports_tbl hsc)).2 hσl π hπ)
      change ThrE.stopped (π • θ • pq) = ThrE.stopped (θ • pq) at h2
      exact ThrE.stopped.inj h2
    exact (hscd.mono_right Finset.subset_union_left).mono_left (supp_subset h1)
  have hgiv : (MvLbl.node (Lbl.join (θ a) (θ • pq)) : MvLbl 𝔸 W Fml Z).given ⊆ Dl :=
    supp_subset hpqD
  have hlw : Disjoint (MvLbl.node (Lbl.join (θ a) (θ • pq)) : MvLbl 𝔸 W Fml Z).names x.wait := by
    show Disjoint ({θ a} ∪ supp (θ • pq)) x.wait
    exact Finset.disjoint_union_left.2 ⟨Finset.disjoint_singleton_left.2
      (Finset.disjoint_left.1 hI.tkWait hmemx'), hpqW⟩

  obtain ⟨y, pre', hyx, hpre', hsh, hpriv, hwait, hpl, hpk, haty⟩ :=
    fwdBindOk E own G Rs F τz d Jr H θ pre gh x (D, σr, (ρ, ga, o)) Dl σl
      (MvLbl.node (Lbl.join (θ a) (θ • pq))) hat.toFwdAtW hgiv hlw

  obtain ⟨-, hIy⟩ := haty.ftb_inv hpool
  obtain ⟨htx, hjμ, hmem, hbda, hθa⟩ := ftj2_thr haty hIy hs hj0
  have hCy : θ a ∉ (bdPerm pre' • y.pool).th.dom := by
    have e : (bdPerm pre' • y.pool).th = (bdPerm pre • x.pool).th := congrArg (fun c => c.th) hpl
    rw [e]; exact hCx
  obtain ⟨-, hnpk⟩ := ftj2_tbl haty hth1 hCy
  have hfixpq : ∀ n ∈ supp (𝔸 := 𝔸) (θ • pq), bdPerm pre' n = n := fun n hn =>
    bdPerm_apply_of
      (fun b hb e => Finset.disjoint_left.1 hpqW hn (e ▸ hwait (haty.proph.wait b hb)))
      (fun b hb e => (hpre' b hb).2 (e ▸ hn))
  set bd' : FinPerm 𝔸 := bdPerm pre' with hbd'
  set μ : FinPerm 𝔸 := bd'⁻¹ * θ with hμ
  have hbdμ : bd' * μ = θ := by rw [hμ, mul_inv_cancel_left]
  have hμpq : μ • pq = θ • pq := by
    rw [hμ, mul_smul]
    exact inv_smul_eq_iff.2 (smul_eq_of_fixes_supp hfixpq).symm
  rw [hθa] at hσl hCy hnpk hyx hmemx'
  obtain ⟨zl, hFly⟩ := haty.fitL

  obtain ⟨R, -, hpR⟩ := Cfg.take_thr hIy.prodOk htx
  obtain ⟨z', hz'1, hz'⟩ := join_xchg hjμ hpR
  have hnp : μ a ∉ y.priv := fun h => Finset.disjoint_left.1 (fwd_priv_apart haty) h
    (Finset.mem_union_right _ (FMap.mem_dom_of_eq_some hσl))
  have hshj : Join _ (hdl W (μ a) (μ • Q₀)) (shown y) := ftd_shown_hdl hz' hnp

  have hsz : Sub (shown y) zl :=
    sub_of_slot (f := σl.part (shown y)) (i := Slot.env) hFly.prod Cfg.env_mem_slots
  have hQθ : μ • Q₀ = θ • Q₀ := by
    have h1 := hdl_sub (Sub.trans ⟨_, hshj⟩ hsz)
    have h2 := hFly.agree.hdls (μ a)
    rw [h1, show σl.toTbl.th.val (μ a) = σl.th.val (μ a) from rfl, hσl] at h2
    have h3 : (some ⟨μ • Q₀⟩ : Option (Excl Fml)) = some ⟨θ • Q₀⟩ := h2
    injection h3 with h4
    injection h4
  rw [← hQθ] at hσl

  have hent : Slot.ent (μ a) ∈ σl.slots := Cfg.ent_mem_slots.2 (FMap.mem_dom_of_eq_some hσl)
  obtain ⟨e₁, E₁, -, hjE, -, hiE⟩ := BigJoin.take2 Cfg.env_mem_slots hent
    (fun h => by cases h) hFly.prod
  have hpe : σl.part (shown y) (Slot.ent (μ a)) = θ • pq := by
    rw [Cfg.part_ent_of hσl]; rfl
  rw [hpe] at hjE
  obtain ⟨w, hw, -⟩ := join_assoc' hiE hjE
  obtain ⟨w₀, hw₀, -⟩ := join_xchg hshj hw

  have hpqP : Disjoint (tkn (θ • pq)) y.priv := by
    have h := haty.slotPriv _ hent
    rwa [hpe] at h
  obtain ⟨xg, hxgj, hxgsh⟩ := ftj2_shown_unjoin hw₀ hpqP
    (Finset.disjoint_left.2 fun ℓ hℓ hP => (Finset.mem_sdiff.1 (Finset.mem_filter.1 hℓ).1).2 hP)
    (fun ℓ hℓ => by
      obtain ⟨hℓd, hℓf⟩ := Finset.mem_filter.1 hℓ
      obtain ⟨hℓd, hℓp⟩ := Finset.mem_sdiff.1 hℓd
      obtain ⟨⟨R₁, e₂⟩, he₂⟩ := FMap.mem_dom_iff.1 hℓd
      rw [he₂] at hℓf
      cases e₂ with
      | held => cases hℓf
      | free r =>
        obtain ⟨cl, hcl, hclh⟩ := hIy.cpFree ℓ R₁ r he₂ hℓp
        refine ⟨cl, ?_, hclh⟩
        have := FMap.join_val_right_none hz'.2.2.1 (a := ℓ) rfl
        rw [← this]
        exact hcl)

  have hj'μ : Join (μ • p₀) (θ • pq) (μ • pp') := by
    have := NomSepAlg.join_smul μ hj0'
    rwa [hμpq] at this
  set κl : (thrSigF 𝔸 Fml S).R ⟨.inr .join, μ a⟩ → Tree (thrSigF 𝔸 Fml S).R Y :=
    fun r => μ • κ (μ⁻¹ • r) with hκl
  set xp : Cfg 𝔸 S W Fml Y := y.pool.setThr (μ s) (κl PUnit.unit) (μ • pp') with hxp
  have hprod : BigJoin (xp.part ((Env.liberal M sem E F).part y.env)) xp.slots xg :=
    ftj2_prod_join hIy.prodOk htx hjμ hj'μ hz' hxgj
  set lbl : MvLbl 𝔸 W Fml Z := .node (.join (μ a) (θ • pq)) with hlbl
  have hsh' : (shown ((LzSt.ftbOut y) xp xg ∅ lbl)) = w₀ := hxgsh
  have hTL : TAct sem σl.toTbl (shown y) (.join (μ a) (θ • pq)) (σl.toTbl.thDel (μ a))
      (shown ((LzSt.ftbOut y) xp xg ∅ lbl)) := by
    rw [hsh']
    exact TAct.join (μ a) (μ • Q₀) (θ • pq) hshj hσl hw₀
  have hMl : Move sem σl (shown y) lbl (σl.withTbl (σl.toTbl.thDel (μ a)))
      (shown ((LzSt.ftbOut y) xp xg ∅ lbl)) :=
    Move.node (EAct.node trivial hTL) (Finset.disjoint_empty_left _)
  have hFl' : Fits sem (σl.withTbl (σl.toTbl.thDel (μ a))) (shown ((LzSt.ftbOut y) xp xg ∅ lbl)) :=
    TAct.fitsAt_env hTL trivial hFly
  have hbsl : BStep M sem y.pool (μ s) ∅ (supp (θ • pq)) (.node (.join (μ a) (θ • pq))) xp :=
    BStep.node htx NodeOf.join
      (TAct.join (T := y.pool.toTbl.thIns (μ a) (μ • Q₀, .stopped (θ • pq))) (μ a) (μ • Q₀)
        (θ • pq) hjμ (FMap.val_insert_self _ _ _) hj'μ)

  have hmvR : (sys M sem (Env.goOn M sem E F d)).move (D, σr, (ρ, ga, o)) acc
      (D ∪ supp pq ∪ supp (𝔸 := 𝔸) z.1, σr.withTbl (σr.toTbl.thDel a),
        (ρ.setThr s (κ PUnit.unit) pp', ga', o)) :=
    EMove.mk hfit (Or.inl ⟨RsThr.thr (LRel.node _) hb, hacc⟩) hMv0 hF hB

  obtain ⟨s₀, hs₀D, hs₀σ, hs₀q, hs₀θ⟩ := haty.names
  have hs₀ρ : Supports (↑s₀ : Set 𝔸) ρ := fun π hπ =>
    congrArg (fun q : (Env.goOn M sem E F d).Q => q.1) (hs₀q π hπ)
  have hs₀o : Supports (↑s₀ : Set 𝔸) o := fun π hπ =>
    congrArg (fun q : (Env.goOn M sem E F d).Q => q.2.2) (hs₀q π hπ)
  have hσth₀ := (Tbl.supports_iff.1 (Cfg.supports_tbl hs₀σ)).2
  have hpqs : Supports (↑s₀ : Set 𝔸) pq := fun π hπ => by
    have h1 := congrArg Prod.snd (FMap.supports_val hσth₀ hth1 π hπ)
    change ThrE.stopped (π • pq) = ThrE.stopped pq at h1
    exact ThrE.stopped.inj h1
  have hbs' : BStep M sem ρ s ∅ (supp pq) (.node (.join a pq)) (ρ.setThr s (κ PUnit.unit) pp') :=
    BStep.node hs NodeOf.join (TAct.join (T := T₀) a Q₀ pq hj0 hth0 hj0')
  obtain ⟨hρ's, -⟩ := BStep.supports hW H.back.pers H.back.noInv hbs' hs₀ρ
  have hgiv' : (MvLbl.node (Lbl.join a pq) : MvLbl 𝔸 W Fml Y).given = supp pq := rfl
  rw [hgiv', Finset.union_empty, Finset.union_eq_left.2 (supp_subset hpqs)] at hρ's
  have hσ's : Supports (↑s₀ : Set 𝔸) (σr.withTbl (σr.toTbl.thDel a)) := hMv0.supports hs₀σ
    (Finset.union_subset (Finset.singleton_subset_iff.2
      (FMap.dom_subset_of_supports hσth₀ (FMap.mem_dom_of_eq_some hth1))) (supp_subset hpqs))
  have hgas : Supports (↑s₀ : Set 𝔸) ga' := Cfg.supports_prod hρ's (lib_part_supports hs₀o) hbj
  have hnames : ∃ s' : Finset 𝔸, s' ⊆ D ∪ supp pq ∪ supp (𝔸 := 𝔸) z.1 ∧
      Supports (↑s' : Set 𝔸) (σr.withTbl (σr.toTbl.thDel a)) ∧
      Supports (↑s' : Set 𝔸)
        ((ρ.setThr s (κ PUnit.unit) pp', ga', o) : (Env.goOn M sem E F d).Q) ∧
      ∀ b ∈ s', θ b ∈ Dl ∪ supp (𝔸 := 𝔸) (θ • pq) ∪ supp (𝔸 := 𝔸) zl.1 :=
    ⟨s₀, hs₀D.trans (Finset.subset_union_left.trans Finset.subset_union_left), hσ's,
      fun π hπ => Prod.ext (hρ's π hπ) (Prod.ext (hgas π hπ) (hs₀o π hπ)),
      fun b hb => Finset.mem_union_left _ (Finset.mem_union_left _ (hs₀θ b hb))⟩

  have hseen : μ a ∈ y.seen := tkn_subset_of_supports hIy.seenProd hmem
  have hpre : ∀ b ∈ pre', b.2 ∉ ∅ ∪ lbl.names := by
    intro b hb h
    have h' : b.2 ∈ ({μ a} ∪ supp (θ • pq) : Finset 𝔸) := by
      rw [Finset.empty_union] at h
      exact h
    rcases Finset.mem_union.1 h' with h' | h'
    · exact haty.proph.seen b hb (Finset.mem_singleton.1 h' ▸ hseen)
    · exact (hpre' b hb).2 h'

  have hbdμs : bd' (μ s) = θ s := by rw [← FinPerm.mul_apply, hbdμ]
  have he1 : bd' • ((κl PUnit.unit : Tree (thrSigF 𝔸 Fml S).R Y), μ • pp') =
      θ • (κ PUnit.unit, pp') := by
    refine Prod.ext ?_ ?_
    · exact (smul_smul bd' μ _).trans (by rw [hbdμ]; rfl)
    · exact (smul_smul bd' μ pp').trans (by rw [hbdμ]; rfl)
  have hpl' : bd' • y.pool.pool = θ • ρ.pool := haty.rest.pool.symm
  have hrest0 : BackPool bd' σl ((LzSt.ftbOut y) xp xg ∅ lbl) (θ • ρ.setThr s (κ PUnit.unit) pp') := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show θ • (ρ.pool.insert s (κ PUnit.unit, pp')) =
        bd' • (y.pool.pool.insert (μ s) (κl PUnit.unit, μ • pp'))
      rw [FMap.smul_insert, FMap.smul_insert, hpl', hbdμs, he1]
    · rw [Cfg.smul_setThr]; exact haty.rest.tok
    · rw [Cfg.smul_setThr]; exact haty.rest.out
    · exact haty.rest.rest
  have hyth : μ a ∉ y.pool.th.dom := fun h => by
    apply hCy
    obtain ⟨e₁, he₁⟩ := FMap.mem_dom_iff.1 h
    have h1 : (bd' • y.pool.th).val (bd' (μ a)) = some (bd' • e₁) := FMap.smul_val_of_some bd' he₁
    rw [hbda] at h1
    exact FMap.mem_dom_of_eq_some h1
  have hrest : BackPool bd' (σl.withTbl (σl.toTbl.thDel (μ a))) ((LzSt.ftbOut y) xp xg ∅ lbl)
      (θ • ρ.setThr s (κ PUnit.unit) pp') :=
    BackPool.of_th_dom hrest0 fun b hb => by
      have hb' : b ≠ μ a := fun h => hyth (h ▸ hb)
      show b ∈ (σl.th.erase (μ a)).dom ↔ b ∈ σl.th.dom
      rw [FMap.dom_erase, Finset.mem_erase]
      exact ⟨fun h => h.2, fun h => ⟨hb', h⟩⟩

  have hsel : SelTh bd' ∅ y (μ a) := ⟨hCy, by simp [hnpk]⟩
  have htbl0 := backTbl_th haty.tbl (μ a) hsel
    (σ' := σl.withTbl (σl.toTbl.thDel (μ a)))
    (τ' := (θ • ρ.setThr s (κ PUnit.unit) pp').withTbl
      (θ • σr.withTbl (σr.toTbl.thDel a)).toTbl) rfl rfl
    (fun b hb => FMap.val_erase_of_ne _ hb)
    (fun b hb => by
      show (θ • σr.th.erase a).val b = (θ • σr.th).val b
      rw [FMap.smul_val, FMap.smul_val, FMap.val_erase_of_ne]
      intro h
      apply hb
      rw [← hθa, ← h, FinPerm.apply_inv_self])
    (by
      show (θ • σr.th.erase a).val (μ a) = (σl.th.erase (μ a)).val (μ a)
      rw [← hθa, FMap.smul_val_apply, FMap.val_erase_self, hθa, FMap.val_erase_self]
      rfl)
  have htbl : BackTbl bd' ∅ (σl.withTbl (σl.toTbl.thDel (μ a))) ((LzSt.ftbOut y) xp xg ∅ lbl)
      ((θ • ρ.setThr s (κ PUnit.unit) pp').withTbl
        (θ • σr.withTbl (σr.toTbl.thDel a)).toTbl) := ⟨htbl0.lk, htbl0.th⟩

  have htkg : Disjoint (tkn xg) y.env.free := by
    rw [tkn_join hxgj]
    refine Finset.disjoint_union_left.2 ⟨haty.tkFree.mono_left (tkn_subset_of_join hz'), ?_⟩
    have h := haty.slotFree _ hent
    rwa [hpe] at h
  have henv : y.env = x.env := haty.env.trans hat.env.symm
  have hgfree : Disjoint (supp (𝔸 := 𝔸) (θ • pq)) x.env.free :=
    htk (.node (θ • Lbl.join a pq)) hCx (LRel.node _)
  have hhid : Disjoint lbl.names y.env.free :=
    Finset.disjoint_union_left.2 ⟨Finset.disjoint_singleton_left.2
      (Finset.disjoint_left.1 haty.tkFree hmem), henv ▸ hgfree⟩
  have hw : Disjoint lbl.names y.wait :=
    Finset.disjoint_union_left.2 ⟨Finset.disjoint_singleton_left.2
      (Finset.disjoint_left.1 hIy.tkWait hmem), hpqW.mono_right hwait⟩
  have hNs : supp (𝔸 := 𝔸) (θ • pq) ⊆ y.seen ∪ ∅ ∪ lbl.names := fun n hn =>
    Finset.mem_union_right _ (Finset.mem_union_right _ hn)

  refine fwdMoveTo_of_W (fwdFlushOk E own G Rs F τz d Jr) H ?_
  exact fwdThr_out_skelV H haty hat.toFwdAtW (Or.imp_right (fun h => ⟨h, rfl⟩) hyx) hsh
    (fun b hb => (hpre' b hb).1) hpriv hpl
    (fun _ _ => rfl) hpool hmvR hacc hFly (LRel.node _) hbsl rfl (fun _ _ h => by cases h)
    (fun _ _ h => by cases h) hprod hhid hw hNs hMl hFl' (Finset.disjoint_empty_left _) hnames
    ⟨haty.round.pool, haty.round.out, haty.round.tok, haty.round.rest⟩ hpre hrest htbl
    haty.restTbl ho hbj htkg (hkp hpool) (ho' (hkp hpool)) hF
    (shD_setThr_of (σ := y.pool) haty.cpShare (fun m _ _ _ _ hc => by
      rw [Cfg.part_thr_of htx] at hc
      exact shD_joinT_cells hjμ hj'μ m (Or.inl hc)) _)

theorem proof_ftjOutOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FtjOutOk M sem E own G Rs F τz d Jr :=
  fun H θ pre gh x D σr σr' q q' B N a pq z l acc hC =>
    proof_ftj2_out E own G Rs F τz d Jr H θ pre gh x D σr σr' q q' B N a pq z l acc hC.1

theorem proof_ftjBindOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FtjBindOk M sem E own G Rs F τz d Jr :=
  fun H θ pre gh x D σr σr' q q' B N a pq z l acc hC =>
    proof_ftj2_out E own G Rs F τz d Jr H θ pre gh x D σr σr' q q' B N a pq z l acc hC.1

theorem proof_fwdThrJoinOk' (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FwdThrJoinOk M sem E own G Rs F τz d Jr :=
  fwdThrJoinOk E own G Rs F τz d Jr (proof_ftjOutOk E own G Rs F τz d Jr)
    (proof_ftjBindOk E own G Rs F τz d Jr)

end

end SSA.V7f394f5c.SC.Pool
