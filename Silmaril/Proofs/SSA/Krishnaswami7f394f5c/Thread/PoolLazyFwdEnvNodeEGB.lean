module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeEGA.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdEnvNodeEGA.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvNodeEGB
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.Named.liberal Env.liberal LibSt)
open _root_.SSA.V15c66f83.SC.Pool (SelLk backTbl_lk backTbl_lk_read supports_noFree)
open _root_.SSA.V292a0645.SC.Pool (supports_lzOf)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt LzSt.seen_subset bdPerm tkn tkn_subset_of_join)
open _root_.SSA.V3d458426.SC.Pool (fwdp_cpHeld fwdp_move fwdp_move_lk)
open _root_.SSA.V6807f849.SC.Pool (sub_of_slot tkn_cell tkn_join)
open _root_.SSA.V76b54c82.SC.Pool (Lbl.isRelease feg_H_free feg_cell_fml feg_env_put feg_give_lz
  feg_slots feg_unhold fen_env_frame fen_given_smul ffl_tkn_shown_priv fty2_shown_split)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_feeNodeRelease (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FeeNodeLblAt Lbl.isRelease M sem E own G Rs F τz d Jr := by
  intro H θ θ' pre gh x D σr σr' q q' B N lab z Dl σl acc hP hat hfit hm hq hbs hfree hpriv hMv
    hF hB _hck _hgv hne hag hNV
  have hnw := feg_names_wait H hat hbs hne hag hNV
  cases lab with
  | fork _ _ => exact hP.elim
  | stop _ _ => exact hP.elim
  | join _ _ => exact hP.elim
  | detach _ => exact hP.elim
  | newlock _ _ _ => exact hP.elim
  | acquire _ _ => exact hP.elim
  | destroy _ _ => exact hP.elim
  | release ℓ pR =>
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
  | @release p₀ p₁ _ _ c₀ _ hc₀ hj₀ _ hsem₀ hjR₀ hj₀' =>
  cases hMv with
  | node hEA _ =>
  cases hEA with
  | node _ hT =>
  cases hT with
  | release _ cl _ _ hj hlk _ _ _ =>

  rcases hat.phase with ⟨hp0, -⟩ | ⟨-, hσo, hI⟩
  · exact absurd hp0 hne

  have hgL : Sub ((Env.liberal M sem E F).part o) g :=
    sub_of_slot (f := ρ.part ((Env.liberal M sem E F).part o)) (i := Slot.env) hat.prodR
      Cfg.env_mem_slots
  have hfml : cl.fml = c₀.fml := feg_cell_fml ⟨_, hj⟩ (Sub.trans ⟨_, hj₀⟩ hgL)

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

  set m : 𝔸 := θ' ℓ with hmdef
  set c' : LCell Fml := θ' • c₀ with hc'
  set gLx : Part 𝔸 W Fml := (Env.liberal M sem E F).part x.env with hgLx
  set gLx' : Part 𝔸 W Fml := (Env.liberal M sem E F).part (θ' • o') with hgLx'
  have hjx0 : Join (θ' • p₀) (cell W m c') gLx := by
    have h := NomSepAlg.join_smul θ' hj₀
    rw [smul_cell] at h
    rw [hgLx, ← hxo, hpart']
    exact h
  have hjxR : Join (θ' • pR) (θ' • p₁) (θ' • p₀) := NomSepAlg.join_smul θ' hjR₀
  have hjx1 : Join (θ' • p₁) (cell W m (c'.setHeld false)) gLx' := by
    have h := NomSepAlg.join_smul θ' hj₀'
    rw [smul_cell] at h
    rw [hgLx', hpart']
    exact h
  obtain ⟨ac, hac1, hac2⟩ := join_xchg (join_comm hjxR) hjx0
  have hmL : m ∈ tkn gLx := tkn_subset_of_join (join_comm hjx0) (by rw [tkn_cell]; simp)
  have hmP : m ∉ x.priv := fun h => Finset.disjoint_left.1 hat.privTk hmL h
  have hkP : Disjoint (tkn (θ' • pR)) x.priv :=
    hat.privTk.mono_left (tkn_subset_of_join (join_comm hac2))

  obtain ⟨pA, hpA, hpAk, hshA⟩ := feg_give_lz (x := x) hI.prodOk hac2 hkP
    (ShClause.slot hat.cpShare) hI.cpFree
  obtain ⟨Yp, hYp, hYc⟩ := fen_env_frame hpA hac1
  obtain ⟨p', hp'⟩ := feg_unhold hYc
  have hprodL : BigJoin (x.pool.part gLx') x.pool.slots p' := feg_env_put hYp hjx1 hp'

  have hc'h : c'.held = true := hc₀
  have hmH : m ∉ (x.pool.lk.dom \ x.priv).filter fun ℓ =>
      (x.pool.lk.val ℓ).map (fun e => e.2.isHeld) = some false := by
    intro hm
    obtain ⟨hp, R, r, hl⟩ := feg_H_free hm
    obtain ⟨cz, hcz, hczf⟩ := hI.cpFree m R r hl hp
    have hsub : Sub (cell W m c') x.prod := Sub.trans ⟨_, hYc⟩ ⟨_, join_comm hpAk⟩
    obtain ⟨cz', e, hc⟩ := cell_sub hsub
    have hcz' : x.prod.2.2.1.val m = some cz := hcz
    rw [hcz'] at e
    cases e
    rcases hc with rfl | ⟨c₁, -, -, -, -, h5⟩
    · rw [hc'h] at hczf; cases hczf
    · rw [hczf, hc'h, Bool.or_true] at h5; cases h5
  have hsh1 : Join (shown ({ x with prod := Yp })) (cell W m c') (shown ({ x with prod := pA })) :=
    fty2_shown_split hYc hmP hmH
  have hsh2 : Join (shown ({ x with prod := Yp })) (cell W m (c'.setHeld false))
      (shown ({ x with prod := p' })) :=
    fty2_shown_split hp' hmP hmH

  set bd : FinPerm 𝔸 := bdPerm pre with hbd
  have hℓs : ℓ ∈ s := FMap.dom_subset_of_supports
    (Tbl.supports_iff.1 (Cfg.supports_tbl hsσ)).1 (FMap.mem_dom_of_eq_some hlk)
  have hlkθ' : (θ' • σr.toTbl).lk.val m = some (θ' • (cl.fml, LockE.held)) :=
    FMap.smul_val_of_some θ' hlk
  have hlkr : (θ • σr.toTbl).lk.val m = some (θ' • cl.fml, LockE.held) := by
    rw [← Cfg.smul_toTbl, ← hθ'σ]; exact hlkθ'
  have hsel : SelLk bd ∅ x m := by
    refine ⟨fun e he hc => ?_, fun he hc => ?_⟩
    · have hT : (θ • σr.toTbl).lk.val m = _ := hat.tbl.lk m
      rw [he] at hT
      simp only at hT
      rw [ite_eq_left hc, hlkr] at hT
      rcases hc with hc | hc
      · exact hmP hc
      · cases hT
        cases hc
    · have hT : (θ • σr.toTbl).lk.val m = _ := hat.tbl.lk m
      rw [he] at hT
      simp only at hT
      rw [ite_eq_left hc, hlkr] at hT
      cases hT
  have hσlm : σl.lk.val m = some (c'.fml, LockE.held) := by
    have h := backTbl_lk_read hat.tbl hsel
    have h' : σl.lk.val m = some (θ' • cl.fml, LockE.held) := h.symm.trans hlkr
    rw [h', hfml]
    rfl

  obtain ⟨p₀L, hp₀1, hp₀2⟩ := join_xchg hsh1 hshA
  have hsemL : θ' • pR ∈ sem c'.fml := hsem θ' _ _ hsem₀
  have hTL : TAct sem σl.toTbl (shown x) (.release m (θ' • pR))
      (σl.toTbl.lkIns m (c'.fml, .free (θ' • pR))) (shown ({ x with prod := p' })) :=
    TAct.release m c' (θ' • pR) hc'h hp₀2 hσlm hsemL (join_comm hp₀1) hsh2
  have hMl : Move sem σl (shown x) (θ' • (MvLbl.node (.release ℓ pR) : MvLbl 𝔸 W Fml Z))
      (σl.withTbl (σl.toTbl.lkIns m (c'.fml, .free (θ' • pR)))) (shown ({ x with prod := p' })) :=
    Move.node (EAct.node trivial hTL) (Finset.disjoint_empty_left _)
  obtain ⟨zl, hzl⟩ := hat.fitL
  have hFl' : Fits sem (σl.withTbl (σl.toTbl.lkIns m (c'.fml, .free (θ' • pR))))
      (shown ({ x with prod := p' })) :=
    TAct.fitsAt_env hTL trivial hzl

  have htbl := backTbl_lk hat.tbl m hsel
    (σ' := σl.withTbl (σl.toTbl.lkIns m (c'.fml, .free (θ' • pR))))
    (τ' := (θ' • ρ).withTbl (θ' • σr.withTbl (σr.toTbl.lkIns ℓ (cl.fml, .free pR))).toTbl)
    (fun b hb => FMap.val_insert_of_ne _ hb _)
    (fun b hb => by
      show (θ' • σr.lk.insert ℓ (cl.fml, LockE.free pR)).val b = (θ • σr.lk).val b
      rw [show θ • σr.lk = (θ • σr).lk from rfl, ← hθ'σ]
      show (θ' • σr.lk.insert ℓ (cl.fml, LockE.free pR)).val b = (θ' • σr.lk).val b
      rw [FMap.smul_val, FMap.smul_val, FMap.val_insert_of_ne]
      intro h
      apply hb
      rw [hmdef, ← h, FinPerm.apply_inv_self])
    (by
      show (θ' • σr.lk.insert ℓ (cl.fml, LockE.free pR)).val (θ' ℓ) =
        (σl.lk.insert m (c'.fml, LockE.free (θ' • pR))).val m
      rw [FMap.smul_val_apply, FMap.val_insert_self, FMap.val_insert_self, hfml]
      rfl)
    rfl
    (by
      show θ' • σr.th = (θ • σr).th
      rw [← hθ'σ]; rfl)

  have hshF : Disjoint (tkn (shown x)) x.env.free := hat.slotFree Slot.env Cfg.env_mem_slots
  have hshP : Disjoint (tkn (shown x)) x.priv := ffl_tkn_shown_priv x
  have hkS : tkn (θ' • pR) ⊆ tkn (shown x) := tkn_subset_of_join (join_comm hshA)
  have htksh : tkn (shown ({ x with prod := p' })) ⊆ tkn (shown x) := by
    have e1 := tkn_join hsh2
    have e2 := tkn_join hsh1
    rw [tkn_cell] at e1 e2
    rw [e1, ← e2]
    exact tkn_subset_of_join hshA
  have htkp : tkn p' ⊆ tkn x.prod := by
    have e1 := tkn_join hp'
    have e2 := tkn_join hYc
    rw [tkn_cell] at e1 e2
    rw [e1, ← e2]
    exact tkn_subset_of_join hpAk
  have htkg : tkn gLx' ⊆ tkn gLx := by
    have e1 := tkn_join hjx1
    have e2 := tkn_join hac1
    rw [tkn_cell] at e1 e2
    rw [e1, ← e2]
    exact tkn_subset_of_join hac2
  have hpo := fwdp_move (P := x.pool.pool.dom) H.back.tokSame hMl ⟨hat.privLk, hat.privTh⟩ hshP
    (by delta MvLbl.made; simp [Lbl.made])
  have hlkS : Slot.lock m ∈ σl.slots := Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hσlm)
  have hslots : (σl.withTbl (σl.toTbl.lkIns m (c'.fml, .free (θ' • pR)))).slots ⊆
      insert (Slot.lock m) σl.slots := by
    rw [Cfg.slots_lkIns]
  have hparts : (σl.withTbl (σl.toTbl.lkIns m (c'.fml, .free (θ' • pR)))).part
      (shown ({ x with prod := p' })) =
      Function.update (σl.part (shown ({ x with prod := p' }))) (Slot.lock m) (θ' • pR) := by
    rw [Cfg.part_lkIns]
    rfl
  refine ⟨⟨by rw [fen_given_smul]; delta MvLbl.given; delta Lbl.given; simp, ?_⟩, fun _ => ⟨p',
    σl.toTbl.lkIns m (c'.fml, .free (θ' • pR)), hprodL, hMl, hFl', ⟨htbl.lk, htbl.th⟩, ?_⟩⟩
  · refine Finset.disjoint_left.2 fun n hn hw => (hnw n hn).elim (fun h => ?_) (fun h => h hw)
    rw [fen_given_smul] at h
    delta MvLbl.given at h; delta Lbl.given at h; simp at h
  · exact
      { tkFree := hat.tkFree.mono_left htkp
        slotFree := feg_slots hslots hparts (fun h => by cases h) (hshF.mono_left hkS)
          (hshF.mono_left htksh) hat.slotFree
        slotPriv := feg_slots hslots hparts (fun h => by cases h) (hshP.mono_left hkS)
          (hshP.mono_left htksh) hat.slotPriv
        privLk := hpo.1
        privTh := hpo.2
        cpHeld := fwdp_cpHeld (B := ∅) hat.cpHeld
          (fun n φ e h => (fwdp_move_lk hMl h).imp id fun h' => by
            delta MvLbl.made at h'; simp [Lbl.made] at h')
          (Finset.disjoint_empty_left _)
        privTk := hat.privTk.mono_left htkg
        keyTbl := by
          have hk := hat.keyFree
          simp only [Finset.disjoint_union_left] at hk
          refine Finset.disjoint_union_left.2 ⟨?_, hk.1.1.1.2⟩
          show Disjoint (σl.lk.insert m (c'.fml, LockE.free (θ' • pR))).dom x.env.free
          rw [FMap.dom_insert, Finset.insert_eq_of_mem (FMap.mem_dom_of_eq_some hσlm)]
          exact hk.1.1.1.1.2
        stop := fun _ _ h => by cases h }

end

end SSA.V7f394f5c.SC.Pool
