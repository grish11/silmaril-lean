module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeEGC.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdEnvNodeEGA.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdEnvNodeEGC.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvNodeEGC
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.Named.liberal Env.liberal LibSt stripTok)
open _root_.SSA.V15c66f83.SC.Pool (backTbl_th supports_noFree)
open _root_.SSA.V292a0645.SC.Pool (supports_lzOf)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt LzSt.seen_subset bdPerm tkn tkn_subset_of_join)
open _root_.SSA.V35c1ddb8.SC.Pool (tkn_subset_of_supports)
open _root_.SSA.V3d458426.SC.Pool (PrivOk fwdp_cpHeld fwdp_move fwdp_move_lk)
open _root_.SSA.V6807f849.SC.Pool (fits_gone_tgt fits_stop_tgt stripTok_of_disjoint stripTok_run_of
  sub_of_slot)
open _root_.SSA.V76b54c82.SC.Pool (Lbl.isStop feg_give_lz feg_lib_give feg_run_clash feg_slots
  feg_two_slots feg_withTbl_self fen_given_smul ffl_tkn_shown_priv shA_part_ne_env)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_feeGoneLoose (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) :
    FeeGoneLoose M sem E own G Rs F τz d := by
  intro θ pre gh x D σr q Dl σl hat n Q hvL hσl p hp
  apply stripTok_of_disjoint
  rcases hat.phase with ⟨-, g, sn, hx, -⟩ | ⟨-, -, hI⟩
  · have hpv : x.priv = ∅ := by rw [hx]; rfl
    rw [hpv]; exact Finset.disjoint_empty_right _
  have hmemL : n ∈ tkn ((Env.liberal M sem E F).part x.env) := by
    unfold tkn; simp [FMap.mem_dom_of_eq_some hvL]
  have hnp : n ∉ x.priv := fun h => Finset.disjoint_left.1 hat.privTk hmemL h
  have hS : Sub ((Env.liberal M sem E F).part x.env) x.prod :=
    sub_of_slot (f := x.pool.part ((Env.liberal M sem E F).part x.env)) (i := Slot.env)
      hI.prodOk Cfg.env_mem_slots
  have hv : x.prod.2.2.2.val n = some ⟨Q⟩ := run_mono hS hvL
  have hsh : (σl.part (shown x) Slot.env).2.2.2.val n = some ⟨Q⟩ := by
    show (stripTok x.priv x.prod).2.2.2.val n = some ⟨Q⟩
    rw [stripTok_run_of hnp]; exact hv
  exact hat.loose Slot.env Cfg.env_mem_slots n Q hsh hσl p hp

theorem proof_feeNodeStop_of (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop)
    (hL : FeeGoneLoose M sem E own G Rs F τz d) :
    FeeNodeLblAt Lbl.isStop M sem E own G Rs F τz d Jr := by
  intro H θ θ' pre gh x D σr σr' q q' B N lab z Dl σl acc hP hat hfit hm hq hbs hfree hpriv hMv
    hF hB _hck _hgv hne hag hNV
  have hnw := feg_names_wait H hat hbs hne hag hNV
  cases lab with
  | fork _ _ => exact hP.elim
  | join _ _ => exact hP.elim
  | detach _ => exact hP.elim
  | newlock _ _ _ => exact hP.elim
  | acquire _ _ => exact hP.elim
  | release _ _ => exact hP.elim
  | destroy _ _ => exact hP.elim
  | stop a pq =>
  have hW := H.back.w1
  have hsem := H.back.semEq
  have hNE := H.back.named
  have libN : (Env.liberal M sem E F).Named G :=
    Env.Named.liberal hW H.back.pers H.back.equiv H.back.noInv hsem hNE H.fEq
  have hgiv : (θ' • (MvLbl.node (.stop a pq) : MvLbl 𝔸 W Fml Z)).given = ∅ := by
    rw [fen_given_smul]; delta MvLbl.given; delta Lbl.given; simp
  have hlab1 : ((θ' • (MvLbl.node (.stop a pq) : MvLbl 𝔸 W Fml Z)).given ⊆ Dl ∧
      Disjoint (θ' • (MvLbl.node (.stop a pq) : MvLbl 𝔸 W Fml Z)).names x.wait) := by
    refine ⟨by rw [hgiv]; exact Finset.empty_subset _, Finset.disjoint_left.2 fun n hn hw =>
      (hnw n hn).elim (fun h => ?_) (fun h => h hw)⟩
    rw [hgiv] at h
    exact absurd h (Finset.notMem_empty _)
  obtain ⟨ρ, g, o⟩ := q
  obtain ⟨ρ', g', o'⟩ := q'
  simp only at hq
  subst ρ'
  simp only at hbs hfree hpriv hMv hF hne hfit ⊢
  cases hm with
  | env _ _ _ hprod =>

  rcases hat.phase with ⟨hp0, -⟩ | ⟨-, hσo, hI⟩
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
  set n : 𝔸 := θ' a with hndef
  set gLx : Part 𝔸 W Fml := (Env.liberal M sem E F).part x.env with hgLx
  set gLx' : Part 𝔸 W Fml := (Env.liberal M sem E F).part (θ' • o') with hgLx'
  set bd : FinPerm 𝔸 := bdPerm pre with hbd
  have hlibx : ∀ k : Part 𝔸 W Fml, Join g' k g → Join gLx' (θ' • k) gLx := by
    intro k hk
    have h := NomSepAlg.join_smul θ' (feg_lib_give hat.prodR hprod hk)
    rw [hgLx, hgLx', ← hxo, hpart', hpart']
    exact h
  obtain ⟨zl, hzl⟩ := hat.fitL
  have hshF : Disjoint (tkn (shown x)) x.env.free := hat.slotFree Slot.env Cfg.env_mem_slots
  have hshP : Disjoint (tkn (shown x)) x.priv := ffl_tkn_shown_priv x

  have hrun : ∀ (k : Part 𝔸 W Fml) (Q : Fml), Join gLx' k gLx → Sub (runTok W n Q) k →
      n ∈ tkn gLx ∧ n ∉ x.priv ∧ n ∈ tkn x.prod ∧ bd n = n ∧
        n ∉ (bd • x.pool).th.dom ∧ gLx.2.2.2.val n = some ⟨Q⟩ := by
    intro k Q hk hsub
    have hsubL : Sub (runTok W n Q) gLx := Sub.trans hsub ⟨_, hk⟩
    have hvL := runTok_sub hsubL
    have hmemL : n ∈ tkn gLx := by
      unfold tkn; simp [FMap.mem_dom_of_eq_some hvL]
    have hnp : n ∉ x.priv := fun h => Finset.disjoint_left.1 hat.privTk hmemL h
    have hmem : n ∈ tkn x.prod := by
      have hS : Sub gLx x.prod := sub_of_slot (f := x.pool.part gLx) (i := Slot.env)
        hI.prodOk Cfg.env_mem_slots
      have hv := run_mono hS hvL
      unfold tkn; simp [FMap.mem_dom_of_eq_some hv]
    have hbda : bd n = n :=
      hat.proph.fix (tkn_subset_of_supports hI.seenProd hmem)
        (Finset.disjoint_left.1 hI.tkWait hmem)
    refine ⟨hmemL, hnp, hmem, hbda, ?_, hvL⟩
    intro h
    rw [Cfg.smul_toTbl, Tbl.smul_th, FMap.smul_dom, FinPerm.mem_map] at h
    have h1 := hat.thPriv h
    have h2 : bd (bd⁻¹ n) = bd⁻¹ n :=
      hat.proph.fix (hI.seenPriv h1) (Finset.disjoint_left.1 hI.privWait h1)
    rw [FinPerm.apply_inv_self] at h2
    exact hnp (h2 ▸ h1)
  have hpo_of : ∀ {σl' : Cfg 𝔸 S W Fml Z} {g₂ : Part 𝔸 W Fml},
      Move sem σl (shown x) (θ' • (MvLbl.node (.stop a pq) : MvLbl 𝔸 W Fml Z)) σl' g₂ →
      PrivOk sem σl'.toTbl x.priv x.pool.pool.dom := fun hMl =>
    fwdp_move H.back.tokSame hMl ⟨hat.privLk, hat.privTh⟩ hshP (by delta MvLbl.made; simp [Lbl.made])
  have hcp_of : ∀ {σl' : Cfg 𝔸 S W Fml Z} {g₂ : Part 𝔸 W Fml},
      Move sem σl (shown x) (θ' • (MvLbl.node (.stop a pq) : MvLbl 𝔸 W Fml Z)) σl' g₂ →
      ∀ (ℓ : 𝔸) (R : Fml), x.pool.lk.val ℓ = some (R, .held) → ℓ ∉ x.priv →
        ∀ (R' : Fml) (e : LockE (Part 𝔸 W Fml)), σl'.lk.val ℓ = some (R', e) → R' = R :=
    fun hMl => fwdp_cpHeld (B := ∅) hat.cpHeld
      (fun _ _ _ h => (fwdp_move_lk hMl h).imp id fun h' => by
        delta MvLbl.made at h'; simp [Lbl.made] at h')
      (Finset.disjoint_empty_left _)
  have hstop : ∀ (P : Part 𝔸 W Fml), stripTok x.priv (θ' • pq) = θ' • pq →
      ∀ (a' : 𝔸) (p : Part 𝔸 W Fml),
        (θ' • (MvLbl.node (.stop a pq) : MvLbl 𝔸 W Fml Z)) = .node (.stop a' p) →
        stripTok x.priv p = p := by
    intro _ h a' p e
    simp only [MvLbl.smul_node, Lbl.smul_stop, MvLbl.node.injEq, Lbl.stop.injEq] at e
    obtain ⟨-, rfl⟩ := e
    exact h
  cases hMv with
  | node hEA _ =>
  cases hEA with
  | node hpl _ => exact hpl.elim
  | gone _ Q _ hj1 hth hpq =>
    have hlx := hlibx (runTok W a Q) hj1
    rw [smul_runTok] at hlx
    obtain ⟨hmemL, hnp, hmem, hbda, hA, hvL⟩ := hrun _ (θ' • Q) hlx ⟨emp, join_comm (join_emp _)⟩
    have hkP : Disjoint (tkn (runTok W n (θ' • Q))) x.priv :=
      hat.privTk.mono_left (tkn_subset_of_join (join_comm hlx))
    obtain ⟨p', hprodL, hp'k, hsh⟩ := feg_give_lz (x := x) hI.prodOk hlx hkP
      (ShClause.slot hat.cpShare) hI.cpFree

    have hthθ' : (θ' • σr.toTbl).th.val n = none := by
      show (θ' • σr.toTbl.th).val (θ' a) = none
      rw [FMap.smul_val_apply, hth]; rfl
    have hthθ : (θ • σr.toTbl).th.val n = none := by
      rw [← Cfg.smul_toTbl, ← hθ'σ]; exact hthθ'
    have hT : (θ • σr.toTbl).th.val n = _ := hat.tbl.th n
    rw [hthθ, ite_eq_right hA] at hT
    by_cases hpk : n ∈ (∅ : Finset 𝔸) ∨ n ∈ x.park.2.1.dom
    ·

      exfalso
      have hpk' : n ∈ x.park.2.1.dom := hpk.resolve_left (Finset.notMem_empty n)
      have hrp : n ∈ x.park.2.2.2.dom := hI.deadRun n hpk'
      obtain ⟨r₀, hr₀⟩ := hI.parkRest
      have hr₀' : Join r₀ x.park x.pool.rest := hr₀
      have hrr : n ∈ x.pool.rest.2.2.2.dom := by
        rw [FMap.join_dom (part_join_iff.1 hr₀').2.2.2]
        exact Finset.mem_union_right _ hrp
      obtain ⟨w, hw⟩ := feg_two_slots hI.prodOk (Cfg.rest_mem_slots (σ := x.pool))
        (Cfg.env_mem_slots (σ := x.pool)) (by simp)
      exact feg_run_clash hw hrr (FMap.mem_dom_of_eq_some hvL)
    rw [ite_eq_right hpk] at hT
    have hσl : σl.th.val n = none := hT.symm
    have hpqL : θ' • pq ∈ sem (θ' • Q) := hsem θ' _ _ hpq
    have hMl : Move sem σl (shown x) (θ' • (MvLbl.node (.stop a pq) : MvLbl 𝔸 W Fml Z))
        (σl.withTbl σl.toTbl) (shown ({ x with prod := p' })) :=
      Move.node (EAct.gone n (θ' • Q) (θ' • pq) hsh hσl hpqL) (Finset.disjoint_empty_left _)
    have hFl' : Fits sem (σl.withTbl σl.toTbl) (shown ({ x with prod := p' })) := by
      rw [feg_withTbl_self]
      exact fits_gone_tgt hzl hσl hsh
    have htbl := backTbl_th hat.tbl n ⟨hA, hpk⟩
      (σ' := σl.withTbl σl.toTbl)
      (τ' := (θ' • ρ).withTbl (θ' • σr.withTbl σr.toTbl).toTbl) rfl
      (by
        show θ' • σr.lk = (θ • σr).lk
        rw [← hθ'σ]; rfl)
      (fun b _ => rfl)
      (fun b _ => by
        show (θ' • σr.th).val b = (θ • σr).th.val b
        rw [← hθ'σ]; rfl)
      (by
        show (θ' • σr.th).val (θ' a) = σl.th.val n
        rw [hσl]
        exact hthθ')
    have hloose := hL θ pre gh x D σr (ρ, g, o) Dl σl hat n (θ' • Q) hvL hσl (θ' • pq) hpqL
    have htksh : tkn (shown ({ x with prod := p' })) ⊆ tkn (shown x) := tkn_subset_of_join hsh
    have hrestF : Disjoint (tkn (σl.part (shown ({ x with prod := p' })) Slot.rest)) x.env.free := by
      rw [shA_part_ne_env σl _ (shown x) (by simp)]
      exact hat.slotFree Slot.rest Cfg.rest_mem_slots
    have hrestP : Disjoint (tkn (σl.part (shown ({ x with prod := p' })) Slot.rest)) x.priv := by
      rw [shA_part_ne_env σl _ (shown x) (by simp)]
      exact hat.slotPriv Slot.rest Cfg.rest_mem_slots
    have hslots : (σl.withTbl σl.toTbl).slots ⊆ insert Slot.rest σl.slots := by
      rw [feg_withTbl_self]
      exact Finset.subset_insert _ _
    have hparts : (σl.withTbl σl.toTbl).part (shown ({ x with prod := p' })) =
        Function.update (σl.part (shown ({ x with prod := p' }))) Slot.rest
          (σl.part (shown ({ x with prod := p' })) Slot.rest) := by
      rw [feg_withTbl_self, Function.update_eq_self]
    have hpo := hpo_of hMl
    refine ⟨hlab1, fun _ => ⟨p', σl.toTbl, hprodL, hMl, hFl', ⟨htbl.lk, htbl.th⟩, ?_⟩⟩
    exact
      { tkFree := hat.tkFree.mono_left (tkn_subset_of_join hp'k)
        slotFree := feg_slots hslots hparts (by simp) hrestF (hshF.mono_left htksh) hat.slotFree
        slotPriv := feg_slots hslots hparts (by simp) hrestP (hshP.mono_left htksh) hat.slotPriv
        privLk := hpo.1
        privTh := hpo.2
        cpHeld := hcp_of hMl
        privTk := hat.privTk.mono_left (tkn_subset_of_join hlx)
        keyTbl := by
          have hk := hat.keyFree
          simp only [Finset.disjoint_union_left] at hk
          exact Finset.disjoint_union_left.2 ⟨hk.1.1.1.1.2, hk.1.1.1.2⟩
        stop := hstop (θ' • pq) hloose }
  | stop _ Q _ hj1 hth hT =>
  cases hT with
  | stop _ Q' _ hth' hpq hj2 =>
  rw [hth] at hth'
  cases hth'

  obtain ⟨k, hk1, hk2⟩ := join_assoc (join_comm hj2) hj1
  have hkx : Join (θ' • pq) (runTok W n (θ' • Q)) (θ' • k) := by
    have h := NomSepAlg.join_smul θ' hk1
    rw [smul_runTok] at h
    exact h
  have hlx := hlibx k hk2
  obtain ⟨hmemL, hnp, hmem, hbda, hA, -⟩ := hrun (θ' • k) (θ' • Q) hlx ⟨_, hkx⟩
  have hkP : Disjoint (tkn (θ' • k)) x.priv :=
    hat.privTk.mono_left (tkn_subset_of_join (join_comm hlx))
  obtain ⟨p', hprodL, hp'k, hsh⟩ := feg_give_lz (x := x) hI.prodOk hlx hkP
    (ShClause.slot hat.cpShare) hI.cpFree

  have has : a ∈ s := FMap.dom_subset_of_supports
    (Tbl.supports_iff.1 (Cfg.supports_tbl hsσ)).2 (FMap.mem_dom_of_eq_some hth)
  have hthθ' : (θ' • σr.toTbl).th.val n = some (θ' • (Q, ThrE.running)) :=
    FMap.smul_val_of_some θ' hth
  have hthθ : (θ • σr.toTbl).th.val n = some (θ' • (Q, ThrE.running)) := by
    rw [← Cfg.smul_toTbl, ← hθ'σ]; exact hthθ'
  have hT : (θ • σr.toTbl).th.val n = _ := hat.tbl.th n
  rw [hthθ, ite_eq_right hA] at hT
  by_cases hpk : n ∈ (∅ : Finset 𝔸) ∨ n ∈ x.park.2.1.dom
  · rw [ite_eq_left hpk] at hT
    cases hT
  rw [ite_eq_right hpk] at hT
  have hσl : σl.th.val n = some (θ' • Q, ThrE.running) := hT.symm

  obtain ⟨hf, hf1, hf2⟩ := join_assoc' hsh hkx
  have hpqL : θ' • pq ∈ sem (θ' • Q) := hsem θ' _ _ hpq
  have hTL : TAct sem σl.toTbl hf (.stop n (θ' • pq))
      (σl.toTbl.thIns n (θ' • Q, .stopped (θ' • pq))) (shown ({ x with prod := p' })) :=
    TAct.stop n (θ' • Q) (θ' • pq) hσl hpqL (join_comm hf1)
  have hMl : Move sem σl (shown x) (θ' • (MvLbl.node (.stop a pq) : MvLbl 𝔸 W Fml Z))
      (σl.withTbl (σl.toTbl.thIns n (θ' • Q, .stopped (θ' • pq)))) (shown ({ x with prod := p' })) :=
    Move.node (EAct.stop n (θ' • Q) (θ' • pq) hf2 hσl hTL) (Finset.disjoint_empty_left _)
  have hFl' : Fits sem (σl.withTbl (σl.toTbl.thIns n (θ' • Q, .stopped (θ' • pq))))
      (shown ({ x with prod := p' })) :=
    fits_stop_tgt hzl hσl hpqL hf2 (join_comm hf1)

  have htbl := backTbl_th hat.tbl n ⟨hA, hpk⟩
    (σ' := σl.withTbl (σl.toTbl.thIns n (θ' • Q, .stopped (θ' • pq))))
    (τ' := (θ' • ρ).withTbl (θ' • σr.withTbl (σr.toTbl.thIns a (Q, .stopped pq))).toTbl) rfl
    (by
      show θ' • σr.lk = (θ • σr).lk
      rw [← hθ'σ]; rfl)
    (fun b hb => FMap.val_insert_of_ne _ hb _)
    (fun b hb => by
      show (θ' • σr.th.insert a (Q, ThrE.stopped pq)).val b = (θ • σr.th).val b
      rw [show θ • σr.th = (θ • σr).th from rfl, ← hθ'σ]
      show (θ' • σr.th.insert a (Q, ThrE.stopped pq)).val b = (θ' • σr.th).val b
      rw [FMap.smul_val, FMap.smul_val, FMap.val_insert_of_ne]
      intro h
      apply hb
      rw [hndef, ← h, FinPerm.apply_inv_self])
    (by
      show (θ' • σr.th.insert a (Q, ThrE.stopped pq)).val (θ' a) =
        (σl.th.insert n (θ' • Q, ThrE.stopped (θ' • pq))).val n
      rw [FMap.smul_val_apply, FMap.val_insert_self, FMap.val_insert_self]
      rfl)

  have hkS : tkn (θ' • k) ⊆ tkn (shown x) := tkn_subset_of_join (join_comm hsh)
  have hpqS : tkn (θ' • pq) ⊆ tkn (shown x) := (tkn_subset_of_join hkx).trans hkS
  have htksh : tkn (shown ({ x with prod := p' })) ⊆ tkn (shown x) := tkn_subset_of_join hsh
  have hpqP : Disjoint (tkn (θ' • pq)) x.priv :=
    hkP.mono_left (tkn_subset_of_join hkx)
  have hnth : n ∈ σl.th.dom := FMap.mem_dom_of_eq_some hσl
  have hslots : (σl.withTbl (σl.toTbl.thIns n (θ' • Q, .stopped (θ' • pq)))).slots ⊆
      insert (Slot.ent n) σl.slots := by
    rw [Cfg.slots_thIns]
  have hparts : (σl.withTbl (σl.toTbl.thIns n (θ' • Q, .stopped (θ' • pq)))).part
      (shown ({ x with prod := p' })) =
      Function.update (σl.part (shown ({ x with prod := p' }))) (Slot.ent n) (θ' • pq) := by
    rw [Cfg.part_thIns]
    rfl
  have hpo := hpo_of hMl
  refine ⟨hlab1, fun _ => ⟨p', σl.toTbl.thIns n (θ' • Q, .stopped (θ' • pq)), hprodL, hMl, hFl',
    ⟨htbl.lk, htbl.th⟩, ?_⟩⟩
  exact
    { tkFree := hat.tkFree.mono_left (tkn_subset_of_join hp'k)
      slotFree := feg_slots hslots hparts (fun h => by cases h) (hshF.mono_left hpqS)
        (hshF.mono_left htksh) hat.slotFree
      slotPriv := feg_slots hslots hparts (fun h => by cases h) (hshP.mono_left hpqS)
        (hshP.mono_left htksh) hat.slotPriv
      privLk := hpo.1
      privTh := hpo.2
      cpHeld := hcp_of hMl
      privTk := hat.privTk.mono_left (tkn_subset_of_join hlx)
      keyTbl := by
        have hk := hat.keyFree
        simp only [Finset.disjoint_union_left] at hk
        refine Finset.disjoint_union_left.2 ⟨hk.1.1.1.1.2, ?_⟩
        show Disjoint (σl.th.insert n (θ' • Q, ThrE.stopped (θ' • pq))).dom x.env.free
        rw [FMap.dom_insert, Finset.insert_eq_of_mem hnth]
        exact hk.1.1.1.2
      stop := hstop (θ' • pq) (stripTok_of_disjoint hpqP) }

theorem proof_feeNodeStop (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FeeNodeLblAt Lbl.isStop M sem E own G Rs F τz d Jr :=
  proof_feeNodeStop_of E own G Rs F τz d Jr (proof_feeGoneLoose E own G Rs F τz d)

end

end SSA.V7f394f5c.SC.Pool
