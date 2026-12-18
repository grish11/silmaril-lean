module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeET.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdEnvNodeEC.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdThrAcqE.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvNodeETA
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.Named.liberal Env.liberal LibSt markHeld stripTok)
open _root_.SSA.V15c66f83.SC.Pool (SelLk backTbl_lk cell_of_join_cell lkIns_smul_self supports_noFree)
open _root_.SSA.V292a0645.SC.Pool (supports_lzOf)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt LzSt.seen_subset bdPerm tkn tkn_subset_of_join)
open _root_.SSA.V35c1ddb8.SC.Pool (tkn_subset_of_supports)
open _root_.SSA.V6807f849.SC.Pool (CellFree CellFree.of_sub tkn_cell tkn_emp tkn_join tkn_subset_supp)
open _root_.SSA.V76b54c82.SC.Pool (Lbl.isAcquire fet_env_take fta2_isHeld_smul fta2_lift fta2_mh_insert
  fta2_smul_val_fix)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Ve2a996fe.SC.Pool ( LzSt.shown_cell_nf)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_feeNodeAcquire (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FeeNodeLblAt Lbl.isAcquire M sem E own G Rs F τz d Jr := by
  intro H θ θ' pre gh x D σr σr' q q' B N lab z Dl σl acc hP hat hfit hm hq hbs hfree hpriv hMv
    hF hB hck hgv hne hag _hNV
  cases lab with
  | fork _ _ => exact hP.elim
  | stop _ _ => exact hP.elim
  | join _ _ => exact hP.elim
  | detach _ => exact hP.elim
  | newlock _ _ _ => exact hP.elim
  | release _ _ => exact hP.elim
  | destroy _ _ => exact hP.elim
  | acquire ℓ r =>
  have hW := H.back.w1
  have hsem := H.back.semEq
  have hNE := H.back.named
  have libN : (Env.liberal M sem E F).Named G :=
    Env.Named.liberal hW H.back.pers H.back.equiv H.back.noInv hsem hNE H.fEq
  obtain ⟨ρ, g, o⟩ := q
  obtain ⟨ρ', g', o'⟩ := q'
  simp only at hq
  subst ρ'
  simp only at hbs hfree hpriv hMv hF hne hfit ⊢
  cases hm with
  | env _ _ hok hprod =>
  obtain ⟨T₀, T₀', hE₀⟩ := hok
  cases hE₀ with
  | node _ hT₀ =>
  cases hT₀ with
  | acquire _ cl₀ _ hh₀ hj₀ _ hj₁₀ hj'₀ =>
  cases hMv with
  | node hEA _ =>
  cases hEA with
  | node _ hT =>
  cases hT with
  | acquire _ cl _ hh hj hlR hj₁ hj' =>
  rename_i L₀ L₁ _ _ _ _ _

  rcases hat.phase with ⟨hp0, -⟩ | ⟨-, -, hI⟩
  · exact absurd hp0 hne

  obtain ⟨s, hsD, hsσ, hsq, hsθ⟩ := hat.names
  have hso : Supports (↑s : Set 𝔸) o :=
    fun π hπ => congrArg (fun q : (Env.goOn M sem E F d).Q => q.2.2) (hsq π hπ)
  have hGD : G ⊆ D := hat.gKnown
  have hxS : Supports (↑Dl : Set 𝔸) x := supports_lzOf
    (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) hat.knownL.state
  have hGDl : G ⊆ Dl := hI.seenG.trans (LzSt.seen_subset (supports_noFree hxS))
  have hsA : ∀ b ∈ s, θ' b = θ b := fun b hb => hag b (hsD hb) (hsθ b hb)
  have hθ'G : ∀ b ∈ G, θ' b = b := fun b hb =>
    (hag b (hGD hb) (by rw [hat.fixG b hb]; exact hGDl hb)).trans (hat.fixG b hb)
  have hθ's : ∀ b ∈ (↑s : Set 𝔸), θ' b = θ b := fun b hb => hsA b hb
  have hθ'σ : θ' • σr = θ • σr := hsσ.smul_eq_of_eqOn hθ's
  have hxo : θ' • o = x.env := (hso.smul_eq_of_eqOn hθ's).trans hat.env.symm
  have hpart' : ∀ q : (Env.liberal M sem E F).Q,
      (Env.liberal M sem E F).part (θ' • q) = θ' • (Env.liberal M sem E F).part q :=
    libN.part θ' hθ'G

  obtain ⟨hℓs, hRs, hes⟩ := Tbl.supports_lk (Cfg.supports_tbl hsσ) hlR
  have hrs : Supports (↑s : Set 𝔸) r := fun π hπ => by
    have h := hes π hπ
    rw [LockE.smul_free] at h
    exact LockE.free.inj h
  have hθℓ : θ' ℓ = θ ℓ := hsA ℓ hℓs
  have hθr : θ' • r = θ • r := hrs.smul_eq_of_eqOn hθ's
  have hθR : θ' • cl.fml = θ • cl.fml :=
    ((supp_supports (𝔸 := 𝔸) cl.fml).mono (Finset.coe_subset.2 hRs)).smul_eq_of_eqOn hθ's
  have hT' : θ' • σr.toTbl = θ • σr.toTbl := congrArg Cfg.toTbl hθ'σ
  set n : 𝔸 := θ ℓ with hn
  set bd : FinPerm 𝔸 := bdPerm pre with hbd

  have hjx₀ : Join (θ' • L₀) (cell W n (θ' • cl₀)) ((Env.liberal M sem E F).part x.env) := by
    have h := NomSepAlg.join_smul θ' hj₀
    rw [smul_cell, hθℓ, ← hpart', hxo] at h
    exact h
  have hjx₁ : Join (θ' • L₀) (cell W n ((θ' • cl₀).setHeld true)) (θ' • L₁) := by
    have h := NomSepAlg.join_smul θ' hj₁₀
    rw [smul_cell, hθℓ] at h
    exact h
  have hjx' : Join (θ' • L₁) (θ • r) ((Env.liberal M sem E F).part (θ' • o')) := by
    have h := NomSepAlg.join_smul θ' hj'₀
    rw [hθr, ← hpart'] at h
    exact h

  have hprodOk : BigJoin (x.pool.part ((Env.liberal M sem E F).part x.env)) x.pool.slots x.prod :=
    hI.prodOk
  obtain ⟨A, hA, hAtake⟩ := fet_env_take hprodOk hjx₀
  have hmem : n ∈ tkn x.prod := tkn_subset_of_join (join_comm hA) (by rw [tkn_cell]; simp)
  have hmemL : n ∈ tkn ((Env.liberal M sem E F).part x.env) :=
    tkn_subset_of_join (join_comm hjx₀) (by rw [tkn_cell]; simp)
  have hnp : n ∉ x.priv := fun h => Finset.disjoint_left.1 hat.privTk hmemL h
  have hbdn : bd n = n :=
    hat.proph.fix (tkn_subset_of_supports hI.seenProd hmem) (Finset.disjoint_left.1 hI.tkWait hmem)

  have hθlk : (θ • σr).lk.val n = some (θ • (cl.fml, LockE.free r)) := FMap.smul_val_of_some θ hlR
  have hθlk' : (θ • σr.withTbl (σr.lkIns ℓ (cl.fml, LockE.held))).lk.val n =
      some (θ • (cl.fml, LockE.held)) := lkIns_smul_self θ σr.toTbl ℓ _

  have hbdx : (bd • x.pool).lk.val n = (x.pool.lk.val n).map fun b => bd • b :=
    fta2_smul_val_fix (m := x.pool.lk) (fun b hb =>
      fta_fix_own hat hne (Finset.mem_union_left _ hb)) n
  have hxheld' : ∀ e, (bd • x.pool).lk.val n = some e → e.2.isHeld = true := by
    rintro ⟨R₁, e⟩ he
    cases e with
    | held => rfl
    | free p =>
      exfalso
      have h1 := hck n R₁ p he hnp
      rw [hθlk', hθlk] at h1
      have h2 := congrArg (Option.map fun e : Fml × LockE (Part 𝔸 W Fml) => e.2.isHeld) h1
      simp [LockE.isHeld] at h2
  have hxheld : ∀ e, x.pool.lk.val n = some e → e.2.isHeld = true := by
    intro e he
    have h1 := hxheld' (bd • e) (by rw [hbdx, he]; rfl)
    rwa [fta2_isHeld_smul] at h1

  have hσl : σl.lk.val n = some (θ • cl.fml, LockE.free (θ • r)) := by
    have h' : (θ • σr).lk.val n = _ := hat.tbl.lk n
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
      rw [ite_eq_right (by rintro (h1 | h1); exacts [hnp h1, by rw [hxheld' e hc] at h1; cases h1])] at h'
      exact h'.symm
  have hpk : n ∉ x.park.2.2.1.dom := fun h => by
    obtain ⟨-, R₂, hR₂⟩ := hI.deadLk n h
    rw [hσl] at hR₂
    cases hR₂
  have hcf : CellFree n x.prod := fta_cellFree_prod hsem hat hne hfit hlR hbdn hpk

  obtain ⟨cz, hcz, -, -⟩ := cell_of_join_cell hA
  have hczf : cz.held = false := hcf cz hcz
  set prod₁ : Part 𝔸 W Fml :=
    (x.prod.1, x.prod.2.1, x.prod.2.2.1.insert n (cz.setHeld true), x.prod.2.2.2) with hprod₁
  have hA₁ : Join A (cell W n ((θ' • cl₀).setHeld true)) prod₁ :=
    cell_flip_part hA hcz (by rw [hczf]; exact hh₀) true
  set Hs : Finset 𝔸 := (x.pool.lk.dom \ x.priv).filter fun ℓ =>
    (x.pool.lk.val ℓ).map (fun e => e.2.isHeld) = some false with hHs
  have hshown : (shown x) = markHeld Hs (stripTok x.priv x.prod) := rfl
  have hnH : n ∉ Hs := fun h => by
    obtain ⟨e, he, hf⟩ := Option.map_eq_some_iff.1 (Finset.mem_filter.1 h).2
    rw [hxheld e he] at hf
    cases hf
  have hshc : (shown x).2.2.1.val n = some cz := by
    rw [LzSt.shown_cell_nf x hxheld hnp, hcz]
  set a₀ : Part 𝔸 W Fml := ((shown x).1, (shown x).2.1, (shown x).2.2.1.erase n, (shown x).2.2.2) with ha₀
  have hjs : Join a₀ (cell W n cz) (shown x) := join_cell_erase hshc
  set sh₁ : Part 𝔸 W Fml := markHeld Hs (stripTok x.priv prod₁) with hsh₁
  have hjs₁ : Join a₀ (cell W n (cz.setHeld true)) sh₁ := by
    have h := cell_flip_part hjs hshc rfl true
    rw [hsh₁, hprod₁, fta2_mh_insert _ hnp hnH, ← hshown]
    exact h

  obtain ⟨zl, hFl⟩ := hat.fitL
  obtain ⟨R₀, hR₀, hjR₀⟩ := Cfg.take_env hFl.prod
  have hnsl : Slot.lock n ∈ σl.slots.erase .env :=
    Finset.mem_erase.2 ⟨(fun h => by cases h), Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hσl)⟩
  obtain ⟨R₁, -, hjR₁⟩ := hR₀.take hnsl
  rw [Cfg.part_lock_of hσl] at hjR₁
  have hjR₁' : Join (θ • r) R₁ R₀ := hjR₁
  obtain ⟨Sx, hjS, hSz⟩ := join_assoc' hjR₀ hjR₁'
  have hzl : zl.2.2.1.val n = some (LCell.full false (θ • cl.fml)) := by
    have ha := hFl.agree.cells n
    change zl.2.2.1.val n = (σl.lk.val n).map _ at ha
    rw [hσl] at ha
    exact ha
  have hcfz : CellFree n zl := fun c hc => by
    rw [hzl] at hc
    cases hc
    rfl
  have hcfS : CellFree n Sx := CellFree.of_sub (Sub.of_join_left hSz) hcfz
  obtain ⟨ar, har, harS⟩ := join_xchg hjs hjS
  obtain ⟨cS, hcS, -⟩ := cell_sub (Sub.of_join_right harS)
  have hsS : cz.held = cS.held := by rw [hczf, hcfS cS hcS]
  have harS₁ := cell_flip_part harS hcS hsS true
  obtain ⟨w₁, hw₁, hw₁S⟩ := join_xchg har harS₁
  obtain rfl := join_func hjs₁ hw₁
  have hczR : cz.fml = θ • cl.fml :=
    (cell_sub_full (Sub.trans (Sub.of_join_right hjs) (Sub.of_join_left hjR₀)) hzl).1

  have hns : Slot.lock n ∈ σl.slots := Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hσl)
  have hpn : σl.part (shown x) (Slot.lock n) = θ • r := by
    rw [Cfg.part_lock_of hσl]; rfl
  have hrP : Disjoint (tkn (θ • r)) x.priv := by
    have h := hat.slotPriv (.lock n) hns
    rwa [hpn] at h
  have hgv' : Disjoint (supp (𝔸 := 𝔸) (θ • r)) x.env.free := hgv
  have hrF : Disjoint (tkn (θ • r)) x.env.free := hgv'.mono_left (tkn_subset_supp _)

  have hHsP : ∀ m ∈ Hs, m ∉ x.priv → ∃ c, prod₁.2.2.1.val m = some c ∧ c.held = false := by
    intro m hm hmP
    have hmn : m ≠ n := fun e => hnH (e ▸ hm)
    obtain ⟨⟨R, e⟩, he, hf⟩ := Option.map_eq_some_iff.1 (Finset.mem_filter.1 hm).2
    cases e with
    | held => cases hf
    | free r'' =>
      obtain ⟨c, hc, hcf'⟩ := hI.cpFree m R r'' he hmP
      exact ⟨c, by rw [hprod₁]; exact (FMap.val_insert_of_ne _ hmn _).trans hc, hcf'⟩
  obtain ⟨xg, hjxg, hxgS⟩ := fta2_lift hrP hHsP hw₁S
  obtain ⟨k', hk'1, hk'2⟩ := join_assoc hjx₁ hjx'
  obtain ⟨k'', hk''1, hk''2⟩ := join_assoc hA₁ hjxg
  obtain rfl := join_func hk'1 hk''1
  have hprodL : BigJoin (x.pool.part ((Env.liberal M sem E F).part (θ' • o'))) x.pool.slots xg :=
    hAtake hk'2 hk''2

  have hσlk : σl.toTbl.lk.val n = some (cz.fml, .free (θ • r)) := by
    rw [hczR]; exact hσl
  set S₁ : Part 𝔸 W Fml := (Sx.1, Sx.2.1, Sx.2.2.1.insert n (cS.setHeld true), Sx.2.2.2) with hS₁
  have hTL : TAct sem σl.toTbl (shown x) (.acquire n (θ • r)) (σl.toTbl.lkIns n (cz.fml, .held))
      S₁ := TAct.acquire n cz (θ • r) hczf hjs hσlk hjs₁ hw₁S
  have hshown' : (shown ({ x with prod := xg })) = S₁ := hxgS
  set σl' : Cfg 𝔸 S W Fml Z := σl.withTbl (σl.toTbl.lkIns n (cz.fml, .held)) with hσl'
  have hMl : Move sem σl (shown x) (.node (.acquire n (θ • r))) σl' (shown ({ x with prod := xg })) := by
    rw [hshown']
    exact Move.node (EAct.node trivial hTL) (Finset.disjoint_empty_left _)
  have hFl' : Fits sem σl' (shown ({ x with prod := xg })) := by
    rw [hshown']
    exact TAct.fitsAt_env hTL trivial hFl
  have hlbl : (θ' • (MvLbl.node (.acquire ℓ r) : MvLbl 𝔸 W Fml Z)) =
      .node (.acquire n (θ • r)) := by
    show MvLbl.node (.acquire (θ' ℓ) (θ' • r)) = _
    rw [hθℓ, hθr]

  have hsel : SelLk bd ∅ x n := by
    refine ⟨fun e he hc => ?_, fun he hc => ?_⟩
    · rcases hc with hc | hc
      · exact hnp hc
      · rw [hxheld' e he] at hc; cases hc
    · have e' : (θ • σr).lk.val n = _ := hat.tbl.lk n
      rw [hθlk, he] at e'
      dsimp only at e'
      rw [ite_eq_left hc] at e'
      cases e'
  have htbl := backTbl_lk hat.tbl n hsel
    (σ' := σl')
    (τ' := (θ' • ρ).withTbl (θ' • σr.withTbl (σr.lkIns ℓ (cl.fml, LockE.held))).toTbl)
    (fun m hm => FMap.val_insert_of_ne _ hm _)
    (fun m hm => by
      show (θ' • σr.toTbl.lkIns ℓ (cl.fml, LockE.held)).lk.val m = (θ • σr.toTbl).lk.val m
      rw [Tbl.smul_lkIns, hT', hθℓ]
      exact FMap.val_insert_of_ne _ hm _)
    (by
      show (θ' • σr.toTbl.lkIns ℓ (cl.fml, LockE.held)).lk.val n =
        (σl.lk.insert n (cz.fml, LockE.held)).val n
      rw [Tbl.smul_lkIns, hT', hθℓ]
      show ((θ • σr.toTbl).lk.insert n (θ' • (cl.fml, LockE.held))).val n = _
      rw [FMap.val_insert_self, FMap.val_insert_self, hczR]
      show some (θ' • cl.fml, θ' • LockE.held) = _
      rw [hθR]
      rfl)
    rfl
    (by
      show (θ' • σr.toTbl.lkIns ℓ (cl.fml, LockE.held)).th = (θ • σr.toTbl).th
      rw [Tbl.smul_lkIns, hT']
      rfl)

  have htkS₁ : tkn S₁ = tkn (shown x) ∪ tkn (θ • r) := by
    rw [tkn_join hw₁S, tkn_join hjs₁, tkn_join hjs, tkn_cell, tkn_cell]
  have htkxg : tkn xg = tkn x.prod ∪ tkn (θ • r) := by
    rw [tkn_join hjxg, tkn_join hA₁, tkn_join hA, tkn_cell, tkn_cell]
  have hslot : ∀ i ∈ σl'.slots, i ∈ σl.slots ∧
      tkn (σl'.part (shown ({ x with prod := xg })) i) ⊆ tkn (σl.part (shown x) i) ∪ tkn (θ • r) := by
    intro i hi
    rw [hσl', Cfg.slots_lkIns, Finset.insert_eq_of_mem hns] at hi
    refine ⟨hi, ?_⟩
    rw [hσl', Cfg.part_lkIns]
    by_cases hil : i = .lock n
    · subst hil
      rw [Function.update_self]
      show tkn (emp : Part 𝔸 W Fml) ⊆ _
      rw [tkn_emp]
      exact Finset.empty_subset _
    · rw [Function.update_of_ne hil]
      by_cases hie : i = .env
      · subst hie
        have hsub : tkn S₁ ⊆ tkn (shown x) ∪ tkn (θ • r) := htkS₁.le
        rw [← hshown'] at hsub
        exact hsub
      · rw [Cfg.part_env σl (shown x), Function.update_of_ne hie]
        exact Finset.subset_union_left
  have hσl'n : σl'.lk.val n = some (cz.fml, LockE.held) := FMap.val_insert_self _ _ _
  have hσl'm : ∀ m, m ≠ n → σl'.lk.val m = σl.lk.val m := fun m hm => FMap.val_insert_of_ne _ hm _
  rw [hlbl]
  refine ⟨⟨?_, ?_⟩, fun _ => ⟨xg, σl.toTbl.lkIns n (cz.fml, .held), hprodL, hMl, hFl', htbl, ?_⟩⟩
  ·
    have h := (Tbl.supports_lk (Cfg.supports_tbl hat.knownL.pool) hσl).2.2
    exact supp_subset fun π hπ => LockE.free.inj (by rw [← LockE.smul_free]; exact h π hπ)
  · obtain ⟨sc, hsc, hscw⟩ := hI.conf
    obtain ⟨h1, -, h3⟩ := Tbl.supports_lk (Cfg.supports_tbl hsc) hσl
    have h2 : supp (𝔸 := 𝔸) (θ • r) ⊆ sc :=
      supp_subset fun π hπ => LockE.free.inj (by rw [← LockE.smul_free]; exact h3 π hπ)
    have hd : Disjoint sc x.wait := (Finset.disjoint_union_right.1 hscw).1
    exact Finset.disjoint_union_left.2 ⟨Finset.disjoint_singleton_left.2 fun h =>
      Finset.disjoint_left.1 hd h1 h, hd.mono_left h2⟩
  · exact
      { tkFree := by
          rw [htkxg]
          exact Finset.disjoint_union_left.2 ⟨hat.tkFree, hrF⟩
        slotFree := fun i hi => (Finset.disjoint_union_left.2
          ⟨hat.slotFree i (hslot i hi).1, hrF⟩).mono_left (hslot i hi).2
        slotPriv := fun i hi => (Finset.disjoint_union_left.2
          ⟨hat.slotPriv i (hslot i hi).1, hrP⟩).mono_left (hslot i hi).2
        privLk := fun m φ e h => by
          by_cases hm : m = n
          · rw [hm, hσl'n] at h
            obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
            exact hat.privLk n _ _ hσlk
          · rw [hσl'm m hm] at h
            exact hat.privLk m φ e h
        privTh := fun m φ e h => hat.privTh m φ e h
        cpHeld := fun m R h1 h2 R' e h3 => by
          by_cases hm : m = n
          · rw [hm] at h1 h2 h3
            rw [hσl'n] at h3
            obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h3)
            exact hat.cpHeld n R h1 h2 _ _ hσlk
          · rw [hσl'm m hm] at h3
            exact hat.cpHeld m R h1 h2 R' e h3
        privTk := by
          rw [tkn_join hk'2, tkn_join hk'1, tkn_cell]
          have h0 := hat.privTk
          rw [tkn_join hjx₀, tkn_cell] at h0
          obtain ⟨h0a, h0b⟩ := Finset.disjoint_union_left.1 h0
          exact Finset.disjoint_union_left.2 ⟨h0a, Finset.disjoint_union_left.2 ⟨h0b, hrP⟩⟩
        keyTbl := by
          have hk := hat.keyFree
          simp only [Finset.disjoint_union_left] at hk
          refine Finset.disjoint_union_left.2 ⟨?_, hk.1.1.1.2⟩
          refine hk.1.1.1.1.2.mono_left ?_
          show (σl.lk.insert n (cz.fml, LockE.held)).dom ⊆ σl.lk.dom
          rw [FMap.dom_insert]
          exact Finset.insert_subset (FMap.mem_dom_of_eq_some hσl) (Finset.Subset.refl _)
        stop := fun _ _ h => by cases h }

end

end SSA.V7f394f5c.SC.Pool
