module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeOldGB.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvNodeOldGC
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LbThr LibSt LibSt.supports_iff markHeld stripTok)
open _root_.SSA.V0ec8184a.SC.Pool (lib_part_smul)
open _root_.SSA.V15c66f83.SC.Pool (backTbl_th thIns_smul_self)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt bdPerm lib_part_supports tkn tkn_subset_of_join)
open _root_.SSA.V35c1ddb8.SC.Pool (BackTbl)
open _root_.SSA.V3d458426.SC.Pool (fwdp_eact)
open _root_.SSA.V6807f849.SC.Pool (stripTok_of_disjoint stripTok_run_of sub_of_slot tkn_mono tkn_runTok)
open _root_.SSA.Vc314fd3e.SC.Pool (LzSt.noFree)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)
open _root_.SSA.Ve4af7af9.SC.Pool (EAct.fitsAt_runs)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

theorem proof_fog_mem_tkn_runTok {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]
    (n : 𝔸) (Q : Fml) : n ∈ tkn (runTok W n Q) := by
  simp [tkn, runTok, FMap.dom_single]

theorem proof_fog_supp_sub (hW : NomSepAlg.W1 𝔸 W) {a b : Part 𝔸 W Fml} (h : Sub a b) :
    supp (𝔸 := 𝔸) a ⊆ supp (𝔸 := 𝔸) b := by
  obtain ⟨r, hr⟩ := h
  rw [part_W1 hW _ _ _ hr]
  exact Finset.subset_union_right

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
  {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}

theorem proof_fonStop :
    FonLblOk fonIsStop M sem E own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' q q' B N lab z Dl σl acc hP hat hfit hm hq hlb _hacc hMv
    hF hB _hck _hgv hne _hfr
  cases lab with
  | fork _ _ => exact hP.elim
  | join _ _ => exact hP.elim
  | newlock _ _ _ => exact hP.elim
  | acquire _ _ => exact hP.elim
  | release _ _ => exact hP.elim
  | detach _ => exact hP.elim
  | destroy _ _ => exact hP.elim
  | stop a pq =>
  have hsem := H.back.semEq
  have hW := H.back.w1
  have hNE := H.back.named
  have hB0 : B = ∅ := fon_lbThr_B hlb
  subst hB0
  obtain ⟨ρ, g, o⟩ := q
  obtain ⟨ρ', g', o'⟩ := q'
  simp only at hq
  subst ρ'
  simp only at hMv hF hne hfit hlb ⊢
  have hxo : θ • o = x.env := hat.env.symm

  have hlb' : LbThr M sem E x.env ∅ (N.map θ.toEmbedding)
      (MvLbl.node (Lbl.stop (θ a) (θ • pq)) : MvLbl 𝔸 W Fml Y) (θ • o') := by
    have h := hlb.smul H.back.equiv hsem hNE hat.fixG
    rw [Finset.map_empty, MvLbl.smul_node, Lbl.smul_stop] at h
    erw [hxo] at h
    exact h
  cases hm with
  | env _ _ hok hprod =>
  obtain ⟨T₀, T₀', hE₀⟩ := hok
  rcases hat.phase with ⟨hp0, -⟩ | ⟨-, -, hI⟩
  · exact absurd hp0 hne
  have hpart : ∀ q : (Env.liberal M sem E F).Q,
      (Env.liberal M sem E F).part (θ • q) = θ • (Env.liberal M sem E F).part q :=
    fun q => lib_part_smul θ q
  set gLx : Part 𝔸 W Fml := (Env.liberal M sem E F).part x.env with hgLx
  set gLx' : Part 𝔸 W Fml := (Env.liberal M sem E F).part (θ • o') with hgLx'
  have hgL : gLx = θ • (Env.liberal M sem E F).part o := by rw [hgLx, ← hxo, hpart]
  set n : 𝔸 := θ a with hn

  obtain ⟨Rr, hRr, hgRr⟩ := Cfg.take_env hat.prodR
  obtain ⟨Rr', hRr', hgRr'⟩ := Cfg.take_env hprod
  have eR : Rr' = Rr := hRr'.func (Cfg.env_others hRr)
  subst eR

  set Hf : Finset 𝔸 := (x.pool.lk.dom \ x.priv).filter fun ℓ =>
    (x.pool.lk.val ℓ).map (fun e => e.2.isHeld) = some false with hHf
  have hHf_mem : ∀ m ∈ Hf, ∃ R r, x.pool.lk.val m = some (R, .free r) ∧ m ∉ x.priv := by
    intro m hm
    obtain ⟨hmem, hfr⟩ := Finset.mem_filter.1 hm
    obtain ⟨hdom, hmp⟩ := Finset.mem_sdiff.1 hmem
    obtain ⟨⟨R, e⟩, he⟩ := FMap.mem_dom_iff.1 hdom
    rw [he] at hfr
    cases e with
    | held => cases hfr
    | free r => exact ⟨R, r, he, hmp⟩
  have hHP : Disjoint Hf x.priv := Finset.disjoint_left.2 fun m hm =>
    (Finset.mem_sdiff.1 (Finset.mem_filter.1 hm).1).2
  have hprodx : BigJoin (x.pool.part gLx) x.pool.slots x.prod := hI.prodOk
  have hfree : ∀ m ∈ Hf, ∀ c, x.prod.2.2.1.val m = some c → c.held = false := by
    intro m hm c hc
    obtain ⟨R, r, h1, h2⟩ := hHf_mem m hm
    obtain ⟨c₀, hc₀, hc₀f⟩ := hI.cpFree m R r h1 h2
    have : x.prod.2.2.1.val m = some c₀ := hc₀
    rw [hc] at this
    rw [Option.some.inj this]
    exact hc₀f
  obtain ⟨Rx, hRx, hgR, hRsh⟩ := fog_rest_share hprodx (fun m hm => by
    obtain ⟨R, r, h1, h2⟩ := hHf_mem m hm
    exact hat.cpShare m R r h1 h2) hfree
  obtain ⟨zl, hzl⟩ := hat.fitL
  set f : Part 𝔸 W Fml → Part 𝔸 W Fml := fun g => markHeld Hf (stripTok x.priv g) with hf
  have hsh0 : (shown x) = f x.prod := rfl

  obtain ⟨s0, -, hs0x, -, hs0w⟩ := hI.libFix
  obtain ⟨-, hs0prod, -, -, -⟩ := LibSt.supports_iff.1 hs0x
  have hgLs : supp (𝔸 := 𝔸) gLx ⊆ s0 :=
    supp_subset (lib_part_supports (o := (LzSt.noFree x).env) hs0x)
  have hprods : supp (𝔸 := 𝔸) x.env.prod ⊆ s0 := supp_subset hs0prod

  have hnfacts : n ∈ tkn gLx →
      n ∉ x.priv ∧ n ∉ x.wait ∧ n ∉ (bdPerm pre • x.pool).th.dom := by
    intro hnL
    have hnx : n ∈ tkn x.prod := tkn_subset_of_join hgR hnL
    have hnp : n ∉ x.priv := fun h => Finset.disjoint_left.1 hat.privTk hnL h
    refine ⟨hnp, fun h => Finset.disjoint_left.1 hI.tkWait hnx h, fun h => ?_⟩
    rw [Cfg.smul_toTbl, Tbl.smul_th, FMap.smul_dom, FinPerm.mem_map] at h
    have h1 := hat.thPriv h
    have h2 : bdPerm pre ((bdPerm pre)⁻¹ n) = (bdPerm pre)⁻¹ n :=
      hat.proph.fix (hI.seenPriv h1) (Finset.disjoint_left.1 hI.privWait h1)
    rw [FinPerm.apply_inv_self] at h2
    exact hnp (h2 ▸ h1)
  have hrtP : ∀ Q : Fml, n ∉ x.priv → Disjoint (tkn (runTok W n Q)) x.priv := fun Q hnp =>
    (Finset.disjoint_singleton_left.2 hnp).mono_left (tkn_runTok n Q)
  have hrtH : ∀ Q : Fml, Disjoint (runTok W n Q).2.2.1.dom Hf := fun Q => by
    show Disjoint (FMap.empty : FMap 𝔸 (LCell Fml)).dom Hf
    simp [FMap.empty]
  have hpriv0 : Disjoint (tkn (shown x)) x.priv := hat.slotPriv .env Cfg.env_mem_slots
  cases hMv with
  | node hEA _ =>
  cases hEA with
  | node hl _ => exact hl.elim
  | stop _ Qr _ hjr hthr hTr =>
    cases hTr with
    | stop _ Q₂ _ hth₂ hpqr hjr2 =>
    rw [hthr] at hth₂
    cases hth₂
    obtain ⟨g₁, hjs, hjq⟩ := fog_stop_dec hgRr hgRr' hE₀ hjr hjr2
    have hjsx : Join (θ • g₁) (runTok W n (θ • Qr)) gLx := by
      have h := NomSepAlg.join_smul θ hjs
      rw [smul_runTok] at h
      rw [hgL]
      exact h
    have hjqx : Join (θ • pq) gLx' (θ • g₁) := by
      have h := NomSepAlg.join_smul θ hjq
      rw [hgLx', hpart]
      exact h
    have hnL : n ∈ tkn gLx := tkn_subset_of_join (join_comm hjsx) (proof_fog_mem_tkn_runTok n _)
    obtain ⟨hnp, hnw, hA⟩ := hnfacts hnL

    have hL : ((θ • ρ).withTbl (θ • σr).toTbl).th.val n = some (θ • Qr, .running) :=
      FMap.smul_val_of_some θ hthr
    have hT := hat.tbl.th n
    rw [hL, ite_eq_right hA] at hT
    by_cases hpk : n ∈ (∅ : Finset 𝔸) ∨ n ∈ x.park.2.1.dom
    · rw [ite_eq_left hpk] at hT
      cases hT
    rw [ite_eq_right hpk] at hT
    have hσl : σl.th.val n = some (θ • Qr, .running) := hT.symm

    obtain ⟨V, hV, hcV⟩ := join_assoc (join_comm hjsx) hgR
    obtain ⟨A, hA', hrA⟩ := join_assoc hjqx hV
    have hprodL : BigJoin (x.pool.part gLx') x.pool.slots A :=
      BigJoin.of_take Cfg.env_mem_slots (Cfg.env_others hRx) hA'
    have hsubV : Sub V x.prod := Sub.of_join_right hcV
    have hsubA : Sub A x.prod := Sub.trans (Sub.of_join_right hrA) hsubV
    have hsubg₁ : Sub (θ • g₁) gLx := Sub.of_join_left hjsx
    have hsubpq : Sub (θ • pq) gLx := Sub.trans (Sub.of_join_left hjqx) hsubg₁
    have hAsh : ∀ m ∈ Hf, ∃ c, A.2.2.1.val m = some c ∧ c.held = false := by
      intro m hm
      obtain ⟨c, hc, -⟩ := hRsh m hm
      have hs := shC_join_right hA' (show (Rx.2.2.1.val m).isSome by rw [hc]; rfl)
      obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 hs
      exact ⟨c', hc', fog_sub_unheld hsubA (hfree m hm) c' hc'⟩
    have hpqP : Disjoint (tkn (θ • pq)) x.priv := hat.privTk.mono_left (tkn_mono hsubpq)
    have hS1 : Join (f V) (runTok W n (θ • Qr)) (shown x) :=
      ftr2_shown_join (join_comm hcV) (hrtP _ hnp) (hrtH _)
    have hS2 : Join (f A) (θ • pq) (f V) :=
      fog_shown_give (join_comm hrA) hpqP hHP hAsh fun m hm => fog_sub_unheld hsubV (hfree m hm)
    set x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) := { x with prod := A } with hx'
    have hsh1 : (shown x') = f A := rfl

    set Tl' : Tbl 𝔸 W Fml := σl.toTbl.thIns n (θ • Qr, .stopped (θ • pq)) with hTl'
    have hTL : TAct sem σl.toTbl (f V) (.stop n (θ • pq)) Tl' (f A) :=
      TAct.stop n (θ • Qr) (θ • pq) hσl (hsem θ _ _ hpqr) (join_comm hS2)
    have hEl : EAct sem σl.toTbl (shown x) (.stop n (θ • pq)) Tl' (shown x') :=
      EAct.stop n (θ • Qr) (θ • pq) hS1 hσl hTL
    have hMl : Move sem σl (shown x) (θ • (MvLbl.node (.stop a pq) : MvLbl 𝔸 W Fml Z))
        (σl.withTbl Tl') (shown x') :=
      Move.node hEl (Finset.disjoint_empty_left _)
    obtain ⟨z', hz', -⟩ := EAct.fitsAt_runs hEl hzl (fun _ _ h => by cases h)

    have htbl : BackTbl (bdPerm pre) ∅ (σl.withTbl Tl') x
        ((θ • ρ).withTbl (θ • σr.withTbl (σr.toTbl.thIns a (Qr, .stopped pq))).toTbl) := by
      refine backTbl_th hat.tbl n ⟨hA, hpk⟩ rfl rfl (fun b hb => ?_) (fun b hb => ?_) ?_
      · show (σl.th.insert n _).val b = σl.th.val b
        rw [FMap.val_insert_of_ne _ hb]
      · show (θ • (σr.toTbl.thIns a (Qr, .stopped pq))).th.val b = (θ • σr.toTbl).th.val b
        rw [Tbl.smul_thIns]
        show ((θ • σr.toTbl).th.insert (θ a) _).val b = _
        rw [FMap.val_insert_of_ne _ hb]
      · show (θ • (σr.toTbl.thIns a (Qr, .stopped pq))).th.val (θ a) = (σl.th.insert n _).val n
        rw [thIns_smul_self, FMap.val_insert_self]
        rfl

    have htkS : tkn (shown x') ⊆ tkn (shown x) := fun b hb =>
      tkn_subset_of_join hS1 (tkn_subset_of_join hS2 hb)
    have htkR : tkn (θ • pq) ⊆ tkn (shown x) := fun b hb =>
      tkn_subset_of_join hS1 (tkn_subset_of_join (join_comm hS2) hb)
    have hslot : ∀ i ∈ (σl.withTbl Tl').slots, ∃ j ∈ σl.slots,
        tkn ((σl.withTbl Tl').part (shown x') i) ⊆ tkn (σl.part (shown x) j) := by
      intro i hi
      rw [Cfg.part_thIns]
      by_cases hil : i = .ent n
      · subst hil
        rw [Function.update_self]
        exact ⟨.env, Cfg.env_mem_slots, htkR⟩
      rw [Function.update_of_ne hil]
      by_cases hie : i = .env
      · subst hie
        exact ⟨.env, Cfg.env_mem_slots, htkS⟩
      · have hi' : i ∈ σl.slots := by
          rw [Cfg.slots_thIns] at hi
          exact (Finset.mem_insert.1 hi).resolve_left hil
        refine ⟨i, hi', ?_⟩
        rw [Cfg.part_env σl (shown x), Function.update_of_ne hie]
    have hlw : Disjoint ({n} ∪ supp (𝔸 := 𝔸) (θ • pq)) x.wait := by
      refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_singleton_left.2 hnw, ?_⟩
      exact hs0w.mono_left ((proof_fog_supp_sub hW hsubpq).trans hgLs)
    have hpriv := fwdp_eact H.back.tokSame hEl ⟨hat.privLk, hat.privTh⟩
      (P := x.pool.pool.dom) hpriv0 (fun _ _ h => by cases h)
    refine ⟨⟨by delta MvLbl.given; delta Lbl.given; simp, hlw⟩,
      fun _ => ⟨A, Tl', hprodL, hMl, ⟨z', hz'⟩, htbl, ?_⟩⟩
    exact
      { tkFree := hat.tkFree.mono_left (tkn_mono hsubA)
        slotFree := fun i hi => by
          obtain ⟨j, hj, hs⟩ := hslot i hi
          exact (hat.slotFree j hj).mono_left hs
        slotPriv := fun i hi => by
          obtain ⟨j, hj, hs⟩ := hslot i hi
          exact (hat.slotPriv j hj).mono_left hs
        privLk := hpriv.1
        privTh := hpriv.2
        cpHeld := fun ℓ₁ R h1 h2 R' e h3 => hat.cpHeld ℓ₁ R h1 h2 R' e h3
        privTk := hat.privTk.mono_left
          (tkn_mono (Sub.trans (Sub.of_join_right hjqx) hsubg₁))
        keyTbl := by
          have hk := hat.keyFree
          simp only [Finset.disjoint_union_left] at hk
          refine Finset.disjoint_union_left.2 ⟨hk.1.1.1.1.2, ?_⟩
          refine hk.1.1.1.2.mono_left ?_
          show (σl.th.insert n _).dom ⊆ σl.th.dom
          rw [FMap.dom_insert, Finset.insert_eq_of_mem (FMap.mem_dom_of_eq_some hσl)]
        stop := fun b p h => by
          simp only [MvLbl.smul_node, Lbl.smul_stop, MvLbl.node.injEq, Lbl.stop.injEq] at h
          obtain ⟨-, rfl⟩ := h
          exact stripTok_of_disjoint hpqP }
  | gone _ Qr _ hjr hthr hpqr =>
    have hjg := fog_gone_dec hgRr hgRr' hE₀ hjr
    have hjgx : Join gLx' (runTok W n (θ • Qr)) gLx := by
      have h := NomSepAlg.join_smul θ hjg
      rw [smul_runTok] at h
      rw [hgL, hgLx', hpart]
      exact h
    have hnL : n ∈ tkn gLx := tkn_subset_of_join (join_comm hjgx) (proof_fog_mem_tkn_runTok n _)
    obtain ⟨hnp, hnw, hA⟩ := hnfacts hnL

    have hL : ((θ • ρ).withTbl (θ • σr).toTbl).th.val n = none := by
      show (θ • σr.th).val (θ a) = none
      rw [FMap.smul_val_apply]
      have : σr.th.val a = none := hthr
      rw [this]
      rfl
    have hT := hat.tbl.th n
    rw [hL, ite_eq_right hA] at hT
    have hσl : σl.th.val n = none := by
      by_cases hpk : n ∈ (∅ : Finset 𝔸) ∨ n ∈ x.park.2.1.dom
      · exfalso
        rcases hpk with h | h
        · exact Finset.notMem_empty _ h
        have hrun : n ∈ x.park.2.2.2.dom := hI.deadRun n h
        obtain ⟨r₀, hr₀⟩ := hI.parkRest
        have hsubR : Sub x.pool.rest Rx :=
          sub_of_slot (f := x.pool.part gLx) hRx
            (Finset.mem_erase.2 ⟨by simp, Cfg.rest_mem_slots⟩)
        obtain ⟨⟨Q'⟩, hQ'⟩ := FMap.mem_dom_iff.1 hrun
        have h1 : Rx.2.2.2.val n = some ⟨Q'⟩ :=
          run_mono (Sub.trans (Sub.of_join_right hr₀) hsubR) hQ'
        have h2 : gLx.2.2.2.val n = some ⟨θ • Qr⟩ := runTok_sub (Sub.of_join_right hjgx)
        exact fog_tok_excl hgR (FMap.mem_dom_of_eq_some h2) (FMap.mem_dom_of_eq_some h1)
      · rw [ite_eq_right hpk] at hT
        exact hT.symm

    obtain ⟨A, hA', hrA⟩ := join_assoc (join_comm hjgx) hgR
    have hprodL : BigJoin (x.pool.part gLx') x.pool.slots A :=
      BigJoin.of_take Cfg.env_mem_slots (Cfg.env_others hRx) hA'
    have hsubA : Sub A x.prod := Sub.of_join_right hrA
    have hS1 : Join (f A) (runTok W n (θ • Qr)) (shown x) :=
      ftr2_shown_join (join_comm hrA) (hrtP _ hnp) (hrtH _)
    set x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) := { x with prod := A } with hx'

    have hsubpq : Sub (θ • pq) x.env.prod := by
      have hlp : BigJoin (x.env.pool.part (E.part x.env.env)) x.env.pool.slots x.env.prod :=
        hI.libProd
      generalize hX : x.env = X at hlb' hlp
      generalize hX' : θ • o' = X' at hlb'
      generalize hBe : (∅ : Finset 𝔸) = Be at hlb'
      generalize hNe : N.map θ.toEmbedding = Ne at hlb'
      cases hlb' with
      | out hbs _ _ _ =>
        cases hbs with
        | stop h1 _ _ =>
          have := sub_of_slot hlp (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some h1))
          rw [Cfg.part_thr_of h1] at this
          exact this
        | stopRest h1 _ _ _ =>
          have := sub_of_slot hlp (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some h1))
          rw [Cfg.part_thr_of h1] at this
          exact this
        | node _ hn _ => cases hn

    have hpqP : Disjoint (tkn (θ • pq)) x.priv := by
      have h2 : gLx.2.2.2.val n = some ⟨θ • Qr⟩ := runTok_sub (Sub.of_join_right hjgx)
      have hv : x.prod.2.2.2.val n = some ⟨θ • Qr⟩ := run_mono (Sub.of_join_left hgR) h2
      have hsh : (σl.part (shown x) Slot.env).2.2.2.val n = some ⟨θ • Qr⟩ := by
        show (stripTok x.priv x.prod).2.2.2.val n = some ⟨θ • Qr⟩
        rw [stripTok_run_of hnp]; exact hv
      exact hat.loose Slot.env Cfg.env_mem_slots n (θ • Qr) hsh hσl (θ • pq)
        (hsem θ _ _ hpqr)

    have hEl : EAct sem σl.toTbl (shown x) (.stop n (θ • pq)) σl.toTbl (shown x') :=
      EAct.gone n (θ • Qr) (θ • pq) hS1 hσl (hsem θ _ _ hpqr)
    have hMl : Move sem σl (shown x) (θ • (MvLbl.node (.stop a pq) : MvLbl 𝔸 W Fml Z))
        (σl.withTbl σl.toTbl) (shown x') :=
      Move.node hEl (Finset.disjoint_empty_left _)
    obtain ⟨z', hz', -⟩ := EAct.fitsAt_runs hEl hzl (fun _ _ h => by cases h)
    have hself : σl.withTbl σl.toTbl = σl := by cases σl; rfl
    have htkS : tkn (shown x') ⊆ tkn (shown x) := fun b hb => tkn_subset_of_join hS1 hb
    have hlw : Disjoint ({n} ∪ supp (𝔸 := 𝔸) (θ • pq)) x.wait := by
      refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_singleton_left.2 hnw, ?_⟩
      exact hs0w.mono_left ((proof_fog_supp_sub hW hsubpq).trans hprods)
    have hpriv := fwdp_eact H.back.tokSame hEl ⟨hat.privLk, hat.privTh⟩
      (P := x.pool.pool.dom) hpriv0 (fun _ _ h => by cases h)
    refine ⟨⟨by delta MvLbl.given; delta Lbl.given; simp, hlw⟩,
      fun _ => ⟨A, σl.toTbl, hprodL, hMl, ⟨z', hz'⟩,
        ⟨fun m => hat.tbl.lk m, fun m => hat.tbl.th m⟩, ?_⟩⟩
    exact
      { tkFree := hat.tkFree.mono_left (tkn_mono hsubA)
        slotFree := fun i hi => by
          rw [hself] at hi ⊢
          by_cases hie : i = .env
          · subst hie
            exact (hat.slotFree .env Cfg.env_mem_slots).mono_left htkS
          · rw [Cfg.part_env σl (shown x), Function.update_of_ne hie]
            exact hat.slotFree i hi
        slotPriv := fun i hi => by
          rw [hself] at hi ⊢
          by_cases hie : i = .env
          · subst hie
            exact (hat.slotPriv .env Cfg.env_mem_slots).mono_left htkS
          · rw [Cfg.part_env σl (shown x), Function.update_of_ne hie]
            exact hat.slotPriv i hi
        privLk := hpriv.1
        privTh := hpriv.2
        cpHeld := fun ℓ₁ R h1 h2 R' e h3 => hat.cpHeld ℓ₁ R h1 h2 R' e h3
        privTk := hat.privTk.mono_left (tkn_mono (Sub.of_join_left hjgx))
        keyTbl := by
          have hk := hat.keyFree
          simp only [Finset.disjoint_union_left] at hk
          exact Finset.disjoint_union_left.2 ⟨hk.1.1.1.1.2, hk.1.1.1.2⟩
        stop := fun b p h => by
          simp only [MvLbl.smul_node, Lbl.smul_stop, MvLbl.node.injEq, Lbl.stop.injEq] at h
          obtain ⟨-, rfl⟩ := h
          exact stripTok_of_disjoint hpqP }

theorem proof_fonGiveOk : FonGiveOk M sem E own G Rs F τz d Jr :=
  (fonLblOk_or (fonRelease (M := M) (sem := sem) E own G Rs F τz d Jr) proof_fonStop).mono
    fun l h => by cases l <;> (delta fonIsGive at *; simp_all [fonIsRel, fonIsStop])

end

end SSA.V76b54c82.SC.Pool
