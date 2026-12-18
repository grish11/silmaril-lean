module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeEGA.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdEnvNodeEGA.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvNodeEGD
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.Named.liberal Env.liberal LibSt)
open _root_.SSA.V15c66f83.SC.Pool (SelLk backTbl_lk supports_noFree)
open _root_.SSA.V292a0645.SC.Pool (supports_lzOf)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt LzSt.seen_subset LzSt.supports_iff bdPerm bdPerm_apply_of tkn
  tkn_subset_of_join)
open _root_.SSA.V35c1ddb8.SC.Pool (Proph tkn_subset_of_supports)
open _root_.SSA.V3d458426.SC.Pool (fwdp_cpHeld fwdp_move fwdp_move_lk)
open _root_.SSA.V6807f849.SC.Pool (Cfg.fresh_of_supports mem_tkn_cell tkn_cell tkn_join tkn_mono)
open _root_.SSA.V76b54c82.SC.Pool (Lbl.isNewlock feg_H_free feg_env_put feg_give_lz feg_slots
  fen_bsEnv_made fen_given_smul ffl_tkn_shown_priv fty2_shown_split)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn LzSt.noFree)
open _root_.SSA.Vf0941925.SC.Pool (fee_bsEnv_tight)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_feeNodeNewlock (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FeeNodeLblAt Lbl.isNewlock M sem E own G Rs F τz d Jr := by
  intro H θ θ' pre gh x D σr σr' q q' B N lab z Dl σl acc hP hat hfit hm hq hbs hfree hpriv hMv
    hF hB _hck _hgv hne hag hNV
  have hnw := feg_names_wait H hat hbs hne hag hNV
  have hNB : N = B := fee_bsEnv_tight H.tight hbs
  cases lab with
  | fork _ _ => exact hP.elim
  | stop _ _ => exact hP.elim
  | join _ _ => exact hP.elim
  | detach _ => exact hP.elim
  | acquire _ _ => exact hP.elim
  | release _ _ => exact hP.elim
  | destroy _ _ => exact hP.elim
  | newlock ℓ R pR =>
  have hW := H.back.w1
  have hsem := H.back.semEq
  have hNE := H.back.named
  have libN : (Env.liberal M sem E F).Named G :=
    Env.Named.liberal hW H.back.pers H.back.equiv H.back.noInv hsem hNE H.fEq

  have hℓB : ℓ ∈ B := fen_bsEnv_made libN hm (by simp [Lbl.made])
  have hℓN : ℓ ∈ N := hNB ▸ hℓB
  have hgiv : (θ' • (MvLbl.node (.newlock ℓ R pR) : MvLbl 𝔸 W Fml Z)).given = ∅ := by
    rw [fen_given_smul]; delta MvLbl.given; delta Lbl.given; simp
  have hlab1 : ((θ' • (MvLbl.node (.newlock ℓ R pR) : MvLbl 𝔸 W Fml Z)).given ⊆ Dl ∧
      Disjoint (θ' • (MvLbl.node (.newlock ℓ R pR) : MvLbl 𝔸 W Fml Z)).names x.wait) := by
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
  | env _ _ hok hprod =>
  obtain ⟨T₀, T₀', hE₀⟩ := hok
  cases hE₀ with
  | node _ hT₀ =>
  cases hT₀ with
  | @newlock A₀ _ _ _ _ hpre₀ _ hsem₀ hjA₀ hjA₀' =>
  cases hMv with
  | node hEA _ =>
  cases hEA with
  | node _ hT =>
  cases hT with
  | newlock _ _ _ _ hlk _ _ _ =>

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
  set m : 𝔸 := θ' ℓ with hmdef
  set gLx : Part 𝔸 W Fml := (Env.liberal M sem E F).part x.env with hgLx
  set gLx' : Part 𝔸 W Fml := (Env.liberal M sem E F).part (θ' • o') with hgLx'
  set bd : FinPerm 𝔸 := bdPerm pre with hbd
  set cN : LCell Fml := LCell.full false (θ' • R) with hcN

  have hmN : m ∈ N.map θ'.toEmbedding := Finset.mem_map_of_mem _ hℓN
  have hmDl : m ∉ Dl := fun h => Finset.disjoint_left.1 hNV hmN
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
  have hmfree : m ∉ x.env.free := fun h => Finset.disjoint_left.1 hNV hmN
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
  have hmwait : m ∉ x.wait := fun h => Finset.disjoint_left.1 hNV hmN
    (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hmpre : m ∉ (pre.map Prod.snd).toFinset := fun h => Finset.disjoint_left.1 hNV hmN
    (Finset.mem_union_right _ h)
  have hseen : (LzSt.noFree x).seen ⊆ Dl := LzSt.seen_subset (supports_noFree hxS)
  have hmseen : m ∉ x.seen := fun h => hmDl (hseen h)
  have hmP : m ∉ x.priv := fun h => hmseen (hI.seenPriv h)
  have hmprod : m ∉ tkn x.prod := fun h => hmseen (tkn_subset_of_supports hI.seenProd h)
  have hxpS : Supports (↑Dl : Set 𝔸) x.pool := (LzSt.supports_iff.1 hxS).1
  have hxlk : x.pool.lk.val m = none := (Cfg.fresh_of_supports hxpS hmDl).2.2.2.1
  have hσllk : σl.lk.val m = none := (Cfg.fresh_of_supports hat.knownL.pool hmDl).2.2.2.1
  have hσlpool : m ∉ σl.pool.dom := (Cfg.fresh_of_supports hat.knownL.pool hmDl).1
  have hxpool : m ∉ x.pool.pool.dom := (Cfg.fresh_of_supports hxpS hmDl).1
  have hmH : m ∉ (x.pool.lk.dom \ x.priv).filter fun ℓ =>
      (x.pool.lk.val ℓ).map (fun e => e.2.isHeld) = some false := by
    intro h
    obtain ⟨-, R', r', hl⟩ := feg_H_free h
    rw [hxlk] at hl
    cases hl
  have hbdm : bd m = m := by
    refine bdPerm_apply_of (fun b hb e => hmwait (e ▸ hat.proph.wait b hb)) (fun b hb e => hmpre ?_)
    rw [← e]
    exact List.mem_toFinset.2 (List.mem_map_of_mem hb)

  have hjx0 : Join (θ' • pR) (θ' • A₀) gLx := by
    have h := NomSepAlg.join_smul θ' hjA₀
    rw [hgLx, ← hxo, hpart']
    exact h
  have hjx1 : Join (θ' • A₀) (cell W m cN) gLx' := by
    have h := NomSepAlg.join_smul θ' hjA₀'
    rw [smul_cell] at h
    rw [hgLx', hpart']
    exact h
  have hkP : Disjoint (tkn (θ' • pR)) x.priv :=
    hat.privTk.mono_left (tkn_subset_of_join hjx0)

  obtain ⟨pA, hpA, hpAk, hshA⟩ :=
    feg_give_lz (x := x) hI.prodOk (join_comm hjx0) hkP (ShClause.slot hat.cpShare) hI.cpFree
  have hmpA : m ∉ pA.2.2.1.dom := fun h =>
    hmprod (tkn_subset_of_join hpAk (mem_tkn_cell h))
  have hp' := join_cell_of_not_mem cN hmpA
  set p' : Part 𝔸 W Fml := (pA.1, pA.2.1, pA.2.2.1.insert m cN, pA.2.2.2) with hp'def
  have hprodL : BigJoin (x.pool.part gLx') x.pool.slots p' := feg_env_put hpA hjx1 hp'
  have hsh2 : Join (shown ({ x with prod := pA })) (cell W m cN) (shown ({ x with prod := p' })) :=
    fty2_shown_split hp' hmP hmH

  have hpreL : Precise sem (θ' • R) := hpre₀.smul hsem θ'
  have hsemL : θ' • pR ∈ sem (θ' • R) := hsem θ' _ _ hsem₀
  have hTL : TAct sem σl.toTbl (shown x) (.newlock m (θ' • R) (θ' • pR))
      (σl.toTbl.lkIns m (θ' • R, .free (θ' • pR))) (shown ({ x with prod := p' })) :=
    TAct.newlock m (θ' • R) (θ' • pR) hpreL hσllk hsemL (join_comm hshA) hsh2
  have hMl : Move sem σl (shown x) (θ' • (MvLbl.node (.newlock ℓ R pR) : MvLbl 𝔸 W Fml Z))
      (σl.withTbl (σl.toTbl.lkIns m (θ' • R, .free (θ' • pR)))) (shown ({ x with prod := p' })) :=
    Move.node (EAct.node trivial hTL) (Finset.disjoint_empty_left _)
  obtain ⟨zl, hzl⟩ := hat.fitL
  have hFl' : Fits sem (σl.withTbl (σl.toTbl.lkIns m (θ' • R, .free (θ' • pR))))
      (shown ({ x with prod := p' })) :=
    TAct.fitsAt_env hTL trivial hzl

  have hown : (bd • x.pool).lk.val m = none := by
    have h := (hI.fix_own (⟨hat.proph.wait, hat.proph.seen, hat.proph.nodup, hat.proph.apart, hat.proph.made⟩ : Proph pre (LzSt.noFree x))).1 m
    have h' : (bd • x.pool).lk.val m = (x.pool.lk.val m).map (bd • ·) := h
    rw [h', hxlk]
    rfl
  have hpark : m ∉ x.park.2.2.1.dom := fun h =>
    hmprod (tkn_mono hI.park_sub (mem_tkn_cell h))
  have hsel : SelLk bd ∅ x m :=
    ⟨fun e he => (by rw [hown] at he; cases he),
      fun _ hc => (hc.elim (Finset.notMem_empty m) hpark)⟩
  have htbl := backTbl_lk hat.tbl m hsel
    (σ' := σl.withTbl (σl.toTbl.lkIns m (θ' • R, .free (θ' • pR))))
    (τ' := (θ' • ρ).withTbl (θ' • σr.withTbl (σr.toTbl.lkIns ℓ (R, .free pR))).toTbl)
    (fun b hb => FMap.val_insert_of_ne _ hb _)
    (fun b hb => by
      show (θ' • σr.lk.insert ℓ (R, LockE.free pR)).val b = (θ • σr.lk).val b
      rw [show θ • σr.lk = (θ • σr).lk from rfl, ← hθ'σ]
      show (θ' • σr.lk.insert ℓ (R, LockE.free pR)).val b = (θ' • σr.lk).val b
      rw [FMap.smul_val, FMap.smul_val, FMap.val_insert_of_ne]
      intro h
      apply hb
      rw [hmdef, ← h, FinPerm.apply_inv_self])
    (by
      show (θ' • σr.lk.insert ℓ (R, LockE.free pR)).val (θ' ℓ) =
        (σl.lk.insert m (θ' • R, LockE.free (θ' • pR))).val m
      rw [FMap.smul_val_apply, FMap.val_insert_self, FMap.val_insert_self]
      rfl)
    rfl
    (by
      show θ' • σr.th = (θ • σr).th
      rw [← hθ'σ]; rfl)

  have hshF : Disjoint (tkn (shown x)) x.env.free := hat.slotFree Slot.env Cfg.env_mem_slots
  have hshP : Disjoint (tkn (shown x)) x.priv := ffl_tkn_shown_priv x
  have hkS : tkn (θ' • pR) ⊆ tkn (shown x) := tkn_subset_of_join (join_comm hshA)
  have hAS : tkn (shown ({ x with prod := pA })) ⊆ tkn (shown x) := tkn_subset_of_join hshA
  have htksh : tkn (shown ({ x with prod := p' })) = tkn (shown ({ x with prod := pA })) ∪ {m} := by
    rw [tkn_join hsh2, tkn_cell]
  have htkp : tkn p' = tkn pA ∪ {m} := by rw [tkn_join hp', tkn_cell]
  have htkg : tkn gLx' = tkn (θ' • A₀) ∪ {m} := by rw [tkn_join hjx1, tkn_cell]
  have hdisj : ∀ {T A : Finset 𝔸} {U : Finset 𝔸}, Disjoint T A → m ∉ A → U ⊆ T →
      Disjoint (U ∪ {m}) A := fun hT hm hU =>
    Finset.disjoint_union_left.2 ⟨hT.mono_left hU, Finset.disjoint_singleton_left.2 hm⟩
  have hpo := fwdp_move (P := x.pool.pool.dom) H.back.tokSame hMl ⟨hat.privLk, hat.privTh⟩ hshP
    (by delta MvLbl.made; simp only [MvLbl.smul_node, Lbl.smul_newlock, Lbl.made]; exact Finset.disjoint_singleton_left.2 hxpool)
  have hslots : (σl.withTbl (σl.toTbl.lkIns m (θ' • R, .free (θ' • pR)))).slots ⊆
      insert (Slot.lock m) σl.slots := by
    rw [Cfg.slots_lkIns]
  have hparts : (σl.withTbl (σl.toTbl.lkIns m (θ' • R, .free (θ' • pR)))).part
      (shown ({ x with prod := p' })) =
      Function.update (σl.part (shown ({ x with prod := p' }))) (Slot.lock m) (θ' • pR) := by
    rw [Cfg.part_lkIns]
    rfl
  refine ⟨hlab1, fun _ => ⟨p', σl.toTbl.lkIns m (θ' • R, .free (θ' • pR)), hprodL, hMl, hFl',
    ⟨htbl.lk, htbl.th⟩, ?_⟩⟩
  exact
    { tkFree := by
        rw [htkp]
        exact hdisj hat.tkFree hmfree (tkn_subset_of_join hpAk)
      slotFree := feg_slots hslots hparts (fun h => by cases h) (hshF.mono_left hkS)
        (by rw [htksh]; exact hdisj hshF hmfree hAS) hat.slotFree
      slotPriv := feg_slots hslots hparts (fun h => by cases h) (hshP.mono_left hkS)
        (by rw [htksh]; exact hdisj hshP hmP hAS) hat.slotPriv
      privLk := hpo.1
      privTh := hpo.2
      cpHeld := fwdp_cpHeld (B := {m}) hat.cpHeld
        (fun n φ e h => (fwdp_move_lk hMl h).imp id fun h' => by
          delta MvLbl.made at h'; simpa [Lbl.made] using h')
        (Finset.disjoint_singleton_left.2 fun h => by
          rw [FMap.mem_dom_iff, hxlk] at h
          obtain ⟨_, h⟩ := h
          cases h)
      privTk := by
        rw [htkg]
        exact hdisj hat.privTk hmP (tkn_subset_of_join (join_comm hjx0))
      keyTbl := by
        have hk := hat.keyFree
        simp only [Finset.disjoint_union_left] at hk
        refine Finset.disjoint_union_left.2 ⟨?_, hk.1.1.1.2⟩
        show Disjoint (σl.lk.insert m (θ' • R, LockE.free (θ' • pR))).dom x.env.free
        rw [FMap.dom_insert, Finset.disjoint_insert_left]
        exact ⟨hmfree, hk.1.1.1.1.2⟩
      stop := fun _ _ h => by cases h }

end

end SSA.V7f394f5c.SC.Pool
