module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeEJ.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvNodeEJA
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.Named.liberal Env.liberal LibSt LibSt.supports_iff markHeld stripTok)
open _root_.SSA.V13afee2b.SC.Pool (ftd_markHeld_join_nocell)
open _root_.SSA.V15c66f83.SC.Pool (backTbl_th supports_noFree)
open _root_.SSA.V292a0645.SC.Pool (supports_lzOf)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt LzSt.seen_subset LzSt.supports_iff bdPerm tkn)
open _root_.SSA.V35c1ddb8.SC.Pool (tkn_subset_of_supports)
open _root_.SSA.V6807f849.SC.Pool (stripTok_eq_of_disjoint stripTok_join tkn_emp tkn_hdl tkn_join
  tkn_runTok tkn_subset_supp)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)
open _root_.SSA.Vf0941925.SC.Pool (fee_bsEnv_tight)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] in
theorem proof_fej_shown_nocell {H P : Finset 𝔸} {y k z : Part 𝔸 W Fml} (hj : Join y k z)
    (hk : Disjoint (tkn k) P) (hc : k.2.2.1 = emp) :
    Join (markHeld H (stripTok P y)) k (markHeld H (stripTok P z)) := by
  have h1 := stripTok_join (P := P) hj
  rw [stripTok_eq_of_disjoint hk] at h1
  exact ftd_markHeld_join_nocell h1 hc

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] in
theorem proof_fej_fork_fitsAt {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g z g' : Part 𝔸 W Fml} {a : 𝔸}
    {Q : Fml} {T' : Tbl 𝔸 W Fml} (h : EAct sem σ.toTbl g (.fork a Q) T' g')
    (hF : FitsAt sem σ g z) (ha : a ∉ z.2.2.2.dom) :
    ∃ z', FitsAt sem (σ.withTbl T') g' z' := by
  cases h with
  | node hl _ => exact hl.elim
  | fork _ _ h1 hj =>
    obtain ⟨z', hz', hA, hzt, -⟩ := TAct.fitsAt h1 hF (i := .env) Cfg.env_mem_slots
      (fun _ => by simp) (fun _ => by simp) rfl
    rw [← Cfg.part_env] at hz'
    obtain ⟨R, hR, hgR⟩ := Cfg.take_env hz'
    have ha' : a ∉ z'.2.2.2.dom := by rw [hzt]; exact ha
    have hj' := join_runTok_of_not_mem Q ha'
    obtain ⟨u, hu, hu'⟩ := join_assoc hgR hj'
    obtain ⟨v, hv, hv'⟩ := join_assoc' hu' (join_comm hu)
    obtain rfl : v = g' := join_func hv hj
    exact ⟨_, BigJoin.of_take Cfg.env_mem_slots (Cfg.env_others hR) hv', hA, h1.good hF.good,
      hF.out⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Zr] in
theorem proof_fej_tkn_hdls (p : Part 𝔸 W Fml) : p.2.1.dom ⊆ tkn p :=
  Finset.subset_union_left.trans Finset.subset_union_left

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Zr] in
theorem proof_fej_tkn_runs (p : Part 𝔸 W Fml) : p.2.2.2.dom ⊆ tkn p := Finset.subset_union_right

theorem proof_feeNodeFork (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FeeNodeLblAt Lbl.isFork M sem E own G Rs F τz d Jr := by
  intro H θ θ' pre gh x D σr σr' q q' B N lab z Dl σl acc hP hat hfit hm hq hbs hfree hpriv hMv
    hF hB _hck _hgv hne hag hNV
  cases lab with
  | stop _ _ => exact hP.elim
  | join _ _ => exact hP.elim
  | detach _ => exact hP.elim
  | newlock _ _ _ => exact hP.elim
  | acquire _ _ => exact hP.elim
  | release _ _ => exact hP.elim
  | destroy _ _ => exact hP.elim
  | fork a Q =>
  have hsem := H.back.semEq
  have hNE := H.back.named
  have libN : (Env.liberal M sem E F).Named G :=
    Env.Named.liberal H.back.w1 H.back.pers H.back.equiv H.back.noInv hsem hNE H.fEq
  have hNB : N = B := fee_bsEnv_tight H.tight hbs
  subst hNB
  have haN : a ∈ N := fen_bsEnv_made hNE hbs (by simp [Lbl.made])
  obtain ⟨ρ, g, o⟩ := q
  obtain ⟨ρ', g', o'⟩ := q'
  simp only at hq
  subst ρ'
  simp only at hbs hfree hpriv hMv hF hne hfit ⊢
  cases hm with
  | env _ _ hok hprod =>
  obtain ⟨T₀, T₀', hE₀⟩ := hok
  cases hE₀ with
  | node hpl _ => exact hpl.elim
  | fork _ _ hT₀ hjr₀ =>
  cases hT₀ with
  | fork _ _ _ hjh₀ =>
  obtain ⟨g₁, hjh₀, hjr₀⟩ : ∃ g₁ : Part 𝔸 W Fml,
      Join ((Env.liberal M sem E F).part o) (hdl W a Q) g₁ ∧
      Join g₁ (runTok W a Q) ((Env.liberal M sem E F).part o') := ⟨_, hjh₀, hjr₀⟩
  cases hMv with
  | node hEA _ =>
  cases hEA with
  | node hpl _ => exact hpl.elim
  | fork _ _ hT _ =>
  cases hT with
  | fork _ _ _ _ =>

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

  have hθaN : θ' a ∈ N.map θ'.toEmbedding := Finset.mem_map_of_mem _ haN
  have hfD : θ' a ∉ Dl := fun h => Finset.disjoint_left.1 hNV hθaN
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
  have hfF : θ' a ∉ x.env.free := fun h => Finset.disjoint_left.1 hNV hθaN
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
  have hfW : θ' a ∉ x.wait := fun h => Finset.disjoint_left.1 hNV hθaN
    (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hseenD : x.seen ⊆ Dl := LzSt.seen_subset hxS
  have hnp : θ' a ∉ x.priv := fun h => hfD (hseenD (hI.seenPriv h))
  have hnprod : θ' a ∉ tkn x.prod := fun h => hfD (hseenD (tkn_subset_of_supports hI.seenProd h))
  have hσlS := Cfg.supports_iff.1 hat.knownL.pool
  have hσlth : σl.toTbl.th.val (θ' a) = none := FMap.val_eq_none fun h => hfD
    (FMap.dom_subset_of_supports (Tbl.supports_iff.1 (Cfg.supports_tbl hat.knownL.pool)).2 h)
  have hσlpool : θ' a ∉ σl.pool.dom := fun h => hfD (FMap.dom_subset_of_supports hσlS.2.1 h)
  have hσlout : θ' a ∉ σl.out.dom := fun h => hfD (FMap.dom_subset_of_supports hσlS.2.2.1 h)
  have hxpS : Supports (↑Dl : Set 𝔸) x.pool := (LzSt.supports_iff.1 hxS).1
  have hxpool : θ' a ∉ x.pool.pool.dom := fun h =>
    hfD (FMap.dom_subset_of_supports (Cfg.supports_iff.1 hxpS).2.1 h)
  have hpkS : Supports (↑Dl : Set 𝔸) x.park := (LzSt.supports_iff.1 hxS).2.2.2.2.2.2.2
  have hnpk : θ' a ∉ x.park.2.1.dom := fun h =>
    hfD (tkn_subset_of_supports hpkS (proof_fej_tkn_hdls _ h))

  set gLx : Part 𝔸 W Fml := (Env.liberal M sem E F).part x.env with hgLx
  set gLx' : Part 𝔸 W Fml := (Env.liberal M sem E F).part (θ' • o') with hgLx'
  have hjx1 : Join gLx (hdl W (θ' a) (θ' • Q)) (θ' • g₁) := by
    have h := NomSepAlg.join_smul θ' hjh₀
    rw [smul_hdl] at h
    rw [hgLx, ← hxo, hpart']
    exact h
  have hjx2 : Join (θ' • g₁) (runTok W (θ' a) (θ' • Q)) gLx' := by
    have h := NomSepAlg.join_smul θ' hjr₀
    rw [smul_runTok] at h
    rw [hgLx', hpart']
    exact h
  have hjp1 := join_hdl_of_not_mem (θ' • Q) (fun h => hnprod (proof_fej_tkn_hdls _ h))
  set p₁ : Part 𝔸 W Fml := (x.prod.1, x.prod.2.1.insert (θ' a) ⟨θ' • Q⟩, x.prod.2.2) with hp₁
  have hjp2 := join_runTok_of_not_mem (z := p₁) (θ' • Q)
    (fun h => hnprod (proof_fej_tkn_runs _ h))
  set p' : Part 𝔸 W Fml := (p₁.1, p₁.2.1, p₁.2.2.1, p₁.2.2.2.insert (θ' a) ⟨θ' • Q⟩) with hp'
  have hp1B : BigJoin (x.pool.part (θ' • g₁)) x.pool.slots p₁ :=
    fej_env_add hI.prodOk hjx1 hjp1
  have hprodL : BigJoin (x.pool.part gLx') x.pool.slots p' := fej_env_add hp1B hjx2 hjp2

  have hshj1 : Join (shown x) (hdl W (θ' a) (θ' • Q)) (shown ({ x with prod := p₁ })) :=
    proof_fej_shown_nocell hjp1 (by rw [tkn_hdl]; exact Finset.disjoint_singleton_left.2 hnp) rfl
  have hshj2 : Join (shown ({ x with prod := p₁ })) (runTok W (θ' a) (θ' • Q))
      (shown ({ x with prod := p' })) :=
    proof_fej_shown_nocell hjp2 ((Finset.disjoint_singleton_left.2 hnp).mono_left (tkn_runTok _ _)) rfl

  have hTL : TAct sem σl.toTbl (shown x) (.fork (θ' a) (θ' • Q))
      (σl.toTbl.thIns (θ' a) (θ' • Q, .running)) (shown ({ x with prod := p₁ })) :=
    TAct.fork (θ' a) (θ' • Q) hσlth hshj1
  have hEL : EAct sem σl.toTbl (shown x) (.fork (θ' a) (θ' • Q))
      (σl.toTbl.thIns (θ' a) (θ' • Q, .running)) (shown ({ x with prod := p' })) :=
    EAct.fork (θ' a) (θ' • Q) hTL hshj2
  have hMl : Move sem σl (shown x) (θ' • (MvLbl.node (.fork a Q) : MvLbl 𝔸 W Fml Z))
      (σl.withTbl (σl.toTbl.thIns (θ' a) (θ' • Q, .running))) (shown ({ x with prod := p' })) :=
    Move.node hEL (by
      show Disjoint {θ' a} (σl.pool.dom ∪ σl.out.dom)
      exact Finset.disjoint_singleton_left.2 fun h =>
        (Finset.mem_union.1 h).elim hσlpool hσlout)
  obtain ⟨zl, hzl⟩ := hat.fitL
  have hzlS : supp (𝔸 := 𝔸) zl ⊆ Dl := supp_subset (Cfg.supports_prod hat.knownL.pool
    (supports_iff_supp.2 (hat.knownL.env.supp_part subset_rfl hat.knownL.state)) hzl.prod)
  have hFl' : Fits sem (σl.withTbl (σl.toTbl.thIns (θ' a) (θ' • Q, .running)))
      (shown ({ x with prod := p' })) :=
    proof_fej_fork_fitsAt hEL hzl fun h => hfD (hzlS (tkn_subset_supp zl (proof_fej_tkn_runs _ h)))

  set bd : FinPerm 𝔸 := bdPerm pre with hbd
  have hA : θ' a ∉ (bd • x.pool).th.dom := by
    intro h
    rw [Cfg.smul_toTbl, Tbl.smul_th, FMap.smul_dom, FinPerm.mem_map] at h
    have h1 := hat.thPriv h
    have h2 : bd (bd⁻¹ (θ' a)) = bd⁻¹ (θ' a) :=
      hat.proph.fix (hI.seenPriv h1) (Finset.disjoint_left.1 hI.privWait h1)
    rw [FinPerm.apply_inv_self] at h2
    exact hnp (h2 ▸ h1)
  have hpk : ¬ (θ' a ∈ (∅ : Finset 𝔸) ∨ θ' a ∈ x.park.2.1.dom) := by
    rintro (h | h)
    · exact absurd h (Finset.notMem_empty _)
    · exact hnpk h
  have htbl := backTbl_th hat.tbl (θ' a) ⟨hA, hpk⟩
    (σ' := σl.withTbl (σl.toTbl.thIns (θ' a) (θ' • Q, .running)))
    (τ' := (θ' • ρ).withTbl (θ' • σr.withTbl (σr.toTbl.thIns a (Q, .running))).toTbl) rfl
    (by
      show θ' • σr.lk = (θ • σr).lk
      rw [← hθ'σ]; rfl)
    (fun b hb => FMap.val_insert_of_ne _ hb _)
    (fun b hb => by
      show (θ' • σr.th.insert a (Q, .running)).val b = (θ • σr.th).val b
      rw [show θ • σr.th = (θ • σr).th from rfl, ← hθ'σ]
      show (θ' • σr.th.insert a (Q, .running)).val b = (θ' • σr.th).val b
      rw [FMap.smul_val, FMap.smul_val, FMap.val_insert_of_ne]
      intro h
      apply hb
      rw [← h, FinPerm.apply_inv_self])
    (by
      show (θ' • σr.th.insert a (Q, .running)).val (θ' a) =
        (σl.th.insert (θ' a) (θ' • Q, .running)).val (θ' a)
      rw [FMap.smul_val_apply, FMap.val_insert_self, FMap.val_insert_self]
      rfl)

  have hshT : tkn (shown ({ x with prod := p' })) ⊆ tkn (shown x) ∪ {θ' a} := by
    rw [tkn_join hshj2, tkn_join hshj1, tkn_hdl]
    exact Finset.union_subset (Finset.union_subset Finset.subset_union_left
      Finset.subset_union_right) ((tkn_runTok _ _).trans Finset.subset_union_right)
  have hslot : ∀ i ∈ (σl.withTbl (σl.toTbl.thIns (θ' a) (θ' • Q, .running))).slots,
      ∃ j ∈ σl.slots, tkn ((σl.withTbl (σl.toTbl.thIns (θ' a) (θ' • Q, .running))).part
        (shown ({ x with prod := p' })) i) ⊆ tkn (σl.part (shown x) j) ∪ {θ' a} := by
    intro i hi
    rw [Cfg.part_thIns]
    by_cases hie : i = .ent (θ' a)
    · subst hie
      refine ⟨.env, Cfg.env_mem_slots, ?_⟩
      rw [Function.update_self]
      show tkn (emp : Part 𝔸 W Fml) ⊆ _
      rw [tkn_emp]
      exact Finset.empty_subset _
    rw [Function.update_of_ne hie]
    rw [Cfg.slots_thIns] at hi
    have hi' : i ∈ σl.slots := (Finset.mem_insert.1 hi).resolve_left hie
    refine ⟨i, hi', ?_⟩
    by_cases hiv : i = .env
    · subst hiv
      exact hshT
    · rw [Cfg.part_env σl (shown x), Function.update_of_ne hiv]
      exact Finset.subset_union_left

  set N' : Finset 𝔸 := N.map θ'.toEmbedding with hN'
  have hbs' : BsEnv sem E (x.env.pool, x.env.prod, x.env.env) N' N'
      (θ' • (MvLbl.node (.fork a Q) : MvLbl 𝔸 W Fml Y)) acc
      ((θ' • o').pool, (θ' • o').prod, (θ' • o').env) := by
    have h := hbs.smul hsem hNE hθ'G
    rw [← hxo]; exact h
  obtain ⟨s0, hGs0, hs0x, -, hs0w⟩ := hI.libFix
  have hs0t : Supports (↑s0 : Set 𝔸) (x.env.pool, x.env.prod, x.env.env) := by
    obtain ⟨e1, e2, e3, -, -⟩ := LibSt.supports_iff.1 hs0x
    exact supports_pair e1 (supports_pair e2 e3)
  obtain ⟨-, hlS⟩ := hbs'.made hNE hGs0 hs0t
  have hlnY : (θ' • (MvLbl.node (.fork a Q) : MvLbl 𝔸 W Fml Y)).names ⊆
      s0 ∪ N' ∪ (θ' • (MvLbl.node (.fork a Q) : MvLbl 𝔸 W Fml Y)).given := MvLbl.supports_iff.1 hlS
  have hN'W : Disjoint N' x.wait :=
    hNV.mono_right (Finset.subset_union_right.trans Finset.subset_union_left)
  refine ⟨⟨by delta MvLbl.given; delta Lbl.given; simp, ?_⟩, fun _ => ⟨p',
    σl.toTbl.thIns (θ' a) (θ' • Q, .running), hprodL, hMl, hFl', ⟨htbl.lk, htbl.th⟩, ?_⟩⟩
  · refine Disjoint.mono_left hlnY ?_
    refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨hs0w, hN'W⟩, ?_⟩
    delta MvLbl.given; delta Lbl.given; simp
  · have hsing : ∀ P : Finset 𝔸, θ' a ∉ P → Disjoint ({θ' a} : Finset 𝔸) P :=
      fun P h => Finset.disjoint_singleton_left.2 h
    exact
      { tkFree := by
          rw [tkn_join hjp2, tkn_join hjp1, tkn_hdl]
          refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨hat.tkFree,
            hsing _ hfF⟩, (hsing _ hfF).mono_left (tkn_runTok _ _)⟩
        slotFree := fun i hi => by
          obtain ⟨j, hj, h⟩ := hslot i hi
          exact Disjoint.mono_left h
            (Finset.disjoint_union_left.2 ⟨hat.slotFree j hj, hsing _ hfF⟩)
        slotPriv := fun i hi => by
          obtain ⟨j, hj, h⟩ := hslot i hi
          exact Disjoint.mono_left h
            (Finset.disjoint_union_left.2 ⟨hat.slotPriv j hj, hsing _ hnp⟩)
        privLk := fun n φ e h => hat.privLk n φ e h
        privTh := fun n φ e' h => by
          by_cases hn : n = θ' a
          · subst hn
            have h' : (σl.th.insert (θ' a) (θ' • Q, .running)).val (θ' a) = some (φ, e') := h
            rw [FMap.val_insert_self] at h'
            cases h'
            exact Or.inr ⟨rfl, hxpool⟩
          · have h' : σl.th.val n = some (φ, e') := by
              rw [← FMap.val_insert_of_ne _ hn]; exact h
            exact hat.privTh n φ e' h'
        cpHeld := fun ℓ R h1 h2 R' e' h3 => hat.cpHeld ℓ R h1 h2 R' e' h3
        privTk := by
          rw [tkn_join hjx2, tkn_join hjx1, tkn_hdl]
          refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨hat.privTk,
            hsing _ hnp⟩, (hsing _ hnp).mono_left (tkn_runTok _ _)⟩
        keyTbl := by
          have hk := hat.keyFree
          simp only [Finset.disjoint_union_left] at hk
          refine Finset.disjoint_union_left.2 ⟨hk.1.1.1.1.2, ?_⟩
          show Disjoint (σl.th.insert (θ' a) (θ' • Q, .running)).dom x.env.free
          rw [FMap.dom_insert]
          exact Finset.disjoint_insert_left.2 ⟨hfF, hk.1.1.1.2⟩
        stop := fun _ _ h => by cases h }

end

end SSA.V76b54c82.SC.Pool
