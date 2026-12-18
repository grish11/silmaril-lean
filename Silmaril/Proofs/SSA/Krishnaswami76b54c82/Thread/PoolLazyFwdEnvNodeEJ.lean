module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeEC.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrJoinC.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvNodeEJ
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.Named.liberal Env.liberal LibSt)
open _root_.SSA.V13afee2b.SC.Pool (ftd_shown_hdl)
open _root_.SSA.V15c66f83.SC.Pool (backTbl_th supports_noFree)
open _root_.SSA.V292a0645.SC.Pool (supports_lzOf)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt LzSt.seen_subset bdPerm tkn tkn_subset_of_join)
open _root_.SSA.V6807f849.SC.Pool (sub_of_slot tkn_hdl tkn_join)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] in
theorem proof_fej_env_add {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g₀ k g' z₀ z' : Part 𝔸 W Fml}
    (h : BigJoin (σ.part g₀) σ.slots z₀) (hj : Join g₀ k g') (hz : Join z₀ k z') :
    BigJoin (σ.part g') σ.slots z' := by
  obtain ⟨R, hR, hgR⟩ := Cfg.take_env h
  obtain ⟨ac, hac, h2⟩ := join_xchg hgR hz
  obtain rfl := join_func hac hj
  exact BigJoin.of_take Cfg.env_mem_slots (Cfg.env_others hR) h2

theorem proof_feeNodeJoin (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FeeNodeLblAt Lbl.isJoin M sem E own G Rs F τz d Jr := by
  intro H θ θ' pre gh x D σr σr' q q' B N lab z Dl σl acc hP hat hfit hm hq hbs hfree hpriv hMv
    hF hB _hck _hgv hne hag _hNV
  cases lab with
  | fork _ _ => exact hP.elim
  | stop _ _ => exact hP.elim
  | detach _ => exact hP.elim
  | newlock _ _ _ => exact hP.elim
  | acquire _ _ => exact hP.elim
  | release _ _ => exact hP.elim
  | destroy _ _ => exact hP.elim
  | join a pq =>
  have hNE := H.back.named
  have libN : (Env.liberal M sem E F).Named G :=
    Env.Named.liberal H.back.w1 H.back.pers H.back.equiv H.back.noInv H.back.semEq hNE H.fEq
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
  | join _ Q₀ _ hj₀ _ hj₀' =>
  obtain ⟨p₀, hj₀, hj₀'⟩ : ∃ p₀ : Part 𝔸 W Fml, Join p₀ (hdl W a Q₀) ((Env.liberal M sem E F).part o) ∧
      Join p₀ pq ((Env.liberal M sem E F).part o') := ⟨_, hj₀, hj₀'⟩
  cases hMv with
  | node hEA _ =>
  cases hEA with
  | node _ hT =>
  cases hT with
  | join _ Q _ hj hth _ =>

  rcases hat.phase with ⟨hp0, -⟩ | ⟨-, hσo, hI⟩
  · exact absurd hp0 hne

  have hgL : Sub ((Env.liberal M sem E F).part o) g :=
    sub_of_slot (f := ρ.part ((Env.liberal M sem E F).part o)) (i := Slot.env) hat.prodR
      Cfg.env_mem_slots
  have hQ : Q₀ = Q := by
    have h1 := hdl_sub ((Sub.of_join_right hj₀).trans hgL)
    have h2 := hdl_sub (Sub.of_join_right hj)
    rw [h1] at h2
    cases h2
    rfl
  subst hQ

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

  have hthθ' : (θ' • σr.toTbl).th.val (θ' a) = some (θ' • (Q₀, ThrE.stopped pq)) :=
    FMap.smul_val_of_some θ' hth
  have hthθ : (θ • σr.toTbl).th.val (θ' a) = some (θ' • (Q₀, ThrE.stopped pq)) := by
    rw [← Cfg.smul_toTbl, ← hθ'σ]; exact hthθ'

  set gLx : Part 𝔸 W Fml := (Env.liberal M sem E F).part x.env with hgLx
  set gLx' : Part 𝔸 W Fml := (Env.liberal M sem E F).part (θ' • o') with hgLx'
  have hjx : Join (θ' • p₀) (hdl W (θ' a) (θ' • Q₀)) gLx := by
    have h := NomSepAlg.join_smul θ' hj₀
    rw [smul_hdl] at h
    rw [hgLx, ← hxo, hpart']
    exact h
  have hjx' : Join (θ' • p₀) (θ' • pq) gLx' := by
    have h := NomSepAlg.join_smul θ' hj₀'
    rw [hgLx', hpart']
    exact h
  obtain ⟨z₀, hz₀B, hz₀⟩ := fen_env_frame hI.prodOk hjx
  have hmem : θ' a ∈ tkn x.prod := tkn_subset_of_join (join_comm hz₀) (by rw [tkn_hdl]; simp)
  have hmemL : θ' a ∈ tkn gLx := tkn_subset_of_join (join_comm hjx) (by rw [tkn_hdl]; simp)
  have hnp : θ' a ∉ x.priv := fun h => Finset.disjoint_left.1 hat.privTk hmemL h
  set bd : FinPerm 𝔸 := bdPerm pre with hbd
  have hA : θ' a ∉ (bd • x.pool).th.dom := by
    intro h
    rw [Cfg.smul_toTbl, Tbl.smul_th, FMap.smul_dom, FinPerm.mem_map] at h
    have h1 := hat.thPriv h
    have h2 : bd (bd⁻¹ (θ' a)) = bd⁻¹ (θ' a) :=
      hat.proph.fix (hI.seenPriv h1) (Finset.disjoint_left.1 hI.privWait h1)
    rw [FinPerm.apply_inv_self] at h2
    exact hnp (h2 ▸ h1)

  have hT : (θ • σr.toTbl).th.val (θ' a) = _ := hat.tbl.th (θ' a)
  rw [hthθ, ite_eq_right hA] at hT
  by_cases hpk : θ' a ∈ (∅ : Finset 𝔸) ∨ θ' a ∈ x.park.2.1.dom
  · rw [ite_eq_left hpk] at hT
    cases hT
  rw [ite_eq_right hpk] at hT
  have hσl : σl.toTbl.th.val (θ' a) = some (θ' • Q₀, .stopped (θ' • pq)) := hT.symm

  obtain ⟨zl, hzl⟩ := hat.fitL
  have hshj : Join _ (hdl W (θ' a) (θ' • Q₀)) (shown x) := ftd_shown_hdl hz₀ hnp
  have hent : Slot.ent (θ' a) ∈ σl.slots := Cfg.ent_mem_slots.2 (FMap.mem_dom_of_eq_some hσl)
  obtain ⟨e₁, E₁, -, hjE, -, hiE⟩ := BigJoin.take2 Cfg.env_mem_slots hent
    (fun h => by cases h) hzl.prod
  have hpe : σl.part (shown x) (Slot.ent (θ' a)) = θ' • pq := by
    rw [Cfg.part_ent_of hσl]; rfl
  rw [hpe] at hjE
  obtain ⟨w, hw, -⟩ := join_assoc' hiE hjE
  obtain ⟨w₀, hw₀, -⟩ := join_xchg hshj hw
  have hpqP : Disjoint (tkn (θ' • pq)) x.priv := by
    have h := hat.slotPriv _ hent
    rwa [hpe] at h
  have hpqF : Disjoint (tkn (θ' • pq)) x.env.free := by
    have h := hat.slotFree _ hent
    rwa [hpe] at h
  obtain ⟨p', hp'j, hp'sh⟩ := ftj2_shown_unjoin hw₀ hpqP
    (Finset.disjoint_left.2 fun ℓ hℓ hP => (Finset.mem_sdiff.1 (Finset.mem_filter.1 hℓ).1).2 hP)
    (fun ℓ hℓ => by
      obtain ⟨hℓd, hℓf⟩ := Finset.mem_filter.1 hℓ
      obtain ⟨hℓd, hℓp⟩ := Finset.mem_sdiff.1 hℓd
      obtain ⟨⟨R₁, e₂⟩, he₂⟩ := FMap.mem_dom_iff.1 hℓd
      rw [he₂] at hℓf
      cases e₂ with
      | held => cases hℓf
      | free r =>
        obtain ⟨cl, hcl, hclh⟩ := hI.cpFree ℓ R₁ r he₂ hℓp
        refine ⟨cl, ?_, hclh⟩
        have := FMap.join_val_right_none hz₀.2.2.1 (a := ℓ) rfl
        rw [← this]
        exact hcl)
  have hprodL : BigJoin (x.pool.part gLx') x.pool.slots p' := proof_fej_env_add hz₀B hjx' hp'j
  have hsh' : (shown ({ x with prod := p' })) = w₀ := hp'sh

  have hTL : TAct sem σl.toTbl (shown x) (.join (θ' a) (θ' • pq)) (σl.toTbl.thDel (θ' a))
      (shown ({ x with prod := p' })) := by
    rw [hsh']
    exact TAct.join (θ' a) (θ' • Q₀) (θ' • pq) hshj hσl hw₀
  have hMl : Move sem σl (shown x) (θ' • (MvLbl.node (.join a pq) : MvLbl 𝔸 W Fml Z))
      (σl.withTbl (σl.toTbl.thDel (θ' a))) (shown ({ x with prod := p' })) :=
    Move.node (EAct.node trivial hTL) (Finset.disjoint_empty_left _)
  have hFl' : Fits sem (σl.withTbl (σl.toTbl.thDel (θ' a))) (shown ({ x with prod := p' })) :=
    TAct.fitsAt_env hTL trivial hzl

  have htbl := backTbl_th hat.tbl (θ' a) ⟨hA, hpk⟩
    (σ' := σl.withTbl (σl.toTbl.thDel (θ' a)))
    (τ' := (θ' • ρ).withTbl (θ' • σr.withTbl (σr.toTbl.thDel a)).toTbl) rfl
    (by
      show θ' • σr.lk = (θ • σr).lk
      rw [← hθ'σ]; rfl)
    (fun b hb => FMap.val_erase_of_ne _ hb)
    (fun b hb => by
      show (θ' • σr.th.erase a).val b = (θ • σr.th).val b
      rw [show θ • σr.th = (θ • σr).th from rfl, ← hθ'σ]
      show (θ' • σr.th.erase a).val b = (θ' • σr.th).val b
      rw [FMap.smul_val, FMap.smul_val, FMap.val_erase_of_ne]
      intro h
      apply hb
      rw [← h, FinPerm.apply_inv_self])
    (by
      show (θ' • σr.th.erase a).val (θ' a) = (σl.th.erase (θ' a)).val (θ' a)
      rw [FMap.smul_val_apply, FMap.val_erase_self, FMap.val_erase_self]
      rfl)

  have hslot : ∀ i ∈ (σl.withTbl (σl.toTbl.thDel (θ' a))).slots,
      i ∈ σl.slots ∧ tkn ((σl.withTbl (σl.toTbl.thDel (θ' a))).part
        (shown ({ x with prod := p' })) i) ⊆
        tkn (σl.part (shown x) i) ∪ tkn (σl.part (shown x) (Slot.ent (θ' a))) := by
    intro i hi
    rw [Cfg.slots_thDel] at hi
    obtain ⟨hne', hi'⟩ := Finset.mem_erase.1 hi
    refine ⟨hi', ?_⟩
    rw [Cfg.part_thDel, Function.update_of_ne hne']
    by_cases hie : i = .env
    · subst hie
      rw [hsh', hpe]
      show tkn w₀ ⊆ tkn (shown x) ∪ tkn (θ' • pq)
      rw [tkn_join hw₀]
      exact Finset.union_subset_union (tkn_subset_of_join hshj) le_rfl
    · rw [Cfg.part_env σl (shown x), Function.update_of_ne hie]
      exact Finset.subset_union_left

  have hσth := (Tbl.supports_iff.1 (Cfg.supports_tbl hat.knownL.pool)).2
  have hpqD : Supports (↑Dl : Set 𝔸) (θ' • pq) := fun π hπ => by
    have h1 := congrArg Prod.snd (FMap.supports_val hσth hσl π hπ)
    change ThrE.stopped (π • θ' • pq) = ThrE.stopped (θ' • pq) at h1
    exact ThrE.stopped.inj h1
  obtain ⟨sc, hsc, hscd⟩ := hI.conf
  have hpqW : Disjoint (supp (𝔸 := 𝔸) (θ' • pq)) x.wait := by
    have h1 : Supports (↑sc : Set 𝔸) (θ' • pq) := fun π hπ => by
      have h2 := congrArg Prod.snd (FMap.supports_val
        (Tbl.supports_iff.1 (Cfg.supports_tbl hsc)).2 hσl π hπ)
      change ThrE.stopped (π • θ' • pq) = ThrE.stopped (θ' • pq) at h2
      exact ThrE.stopped.inj h2
    exact (hscd.mono_right Finset.subset_union_left).mono_left (supp_subset h1)
  refine ⟨⟨supp_subset hpqD, ?_⟩, fun _ => ⟨p', σl.toTbl.thDel (θ' a), hprodL, hMl, hFl',
    ⟨htbl.lk, htbl.th⟩, ?_⟩⟩
  · show Disjoint ({θ' a} ∪ supp (θ' • pq)) x.wait
    exact Finset.disjoint_union_left.2 ⟨Finset.disjoint_singleton_left.2
      (Finset.disjoint_left.1 hI.tkWait hmem), hpqW⟩
  · exact
      { tkFree := by
          rw [tkn_join hp'j]
          exact Finset.disjoint_union_left.2
            ⟨hat.tkFree.mono_left (tkn_subset_of_join hz₀), hpqF⟩
        slotFree := fun i hi => by
          obtain ⟨h1, h2⟩ := hslot i hi
          refine Disjoint.mono_left h2 (Finset.disjoint_union_left.2 ⟨hat.slotFree i h1, ?_⟩)
          rw [hpe]; exact hpqF
        slotPriv := fun i hi => by
          obtain ⟨h1, h2⟩ := hslot i hi
          refine Disjoint.mono_left h2 (Finset.disjoint_union_left.2 ⟨hat.slotPriv i h1, ?_⟩)
          rw [hpe]; exact hpqP
        privLk := fun n φ e h => hat.privLk n φ e h
        privTh := fun n φ e' h => by
          have hn : n ≠ θ' a := fun hn => by
            subst hn
            have : (σl.th.erase (θ' a)).val (θ' a) = none := FMap.val_erase_self _ _
            rw [show (σl.withTbl (σl.toTbl.thDel (θ' a))).th = σl.th.erase (θ' a) from rfl,
              this] at h
            cases h
          have h' : σl.th.val n = some (φ, e') := by
            rw [← FMap.val_erase_of_ne _ hn]; exact h
          exact hat.privTh n φ e' h'
        cpHeld := fun ℓ R h1 h2 R' e' h3 => hat.cpHeld ℓ R h1 h2 R' e' h3
        privTk := by
          rw [tkn_join hjx']
          exact Finset.disjoint_union_left.2
            ⟨hat.privTk.mono_left (tkn_subset_of_join hjx), hpqP⟩
        keyTbl := by
          have hk := hat.keyFree
          simp only [Finset.disjoint_union_left] at hk
          refine Finset.disjoint_union_left.2 ⟨hk.1.1.1.1.2, ?_⟩
          refine hk.1.1.1.2.mono_left ?_
          show (σl.th.erase (θ' a)).dom ⊆ σl.th.dom
          rw [FMap.dom_erase]
          exact Finset.erase_subset _ _
        stop := fun _ _ h => by cases h }

end

end SSA.V76b54c82.SC.Pool
