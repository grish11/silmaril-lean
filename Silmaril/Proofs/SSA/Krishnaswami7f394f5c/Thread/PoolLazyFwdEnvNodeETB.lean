module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeET.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrDesB.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdEnvNodeEC.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdThrAcqE.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdThrDesB.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvNodeETB
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.Named.liberal Env.liberal LibSt markHeld stripTok)
open _root_.SSA.V15c66f83.SC.Pool (SelLk backTbl_lk lkDel_smul_self supports_noFree)
open _root_.SSA.V292a0645.SC.Pool (supports_lzOf)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt LzSt.seen_subset bdPerm tkn tkn_subset_of_join)
open _root_.SSA.V6807f849.SC.Pool (mem_tkn_cell sub_of_slot tkn_cell tkn_join tkn_subset_supp)
open _root_.SSA.V76b54c82.SC.Pool (Lbl.isDestroy fet_env_take fta2_isHeld_smul fta2_smul_val_fix
  fty2_shown_split fty2_take_prod)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_feeNodeDestroy (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FeeNodeLblAt Lbl.isDestroy M sem E own G Rs F τz d Jr := by
  intro H θ θ' pre gh x D σr σr' q q' B N lab z Dl σl acc hP hat hfit hm hq hbs hfree hpriv hMv
    hF hB hck hgv hne hag _hNV
  cases lab with
  | fork _ _ => exact hP.elim
  | stop _ _ => exact hP.elim
  | join _ _ => exact hP.elim
  | detach _ => exact hP.elim
  | newlock _ _ _ => exact hP.elim
  | acquire _ _ => exact hP.elim
  | release _ _ => exact hP.elim
  | destroy ℓ r =>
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
  | destroy _ R₀ _ hj₀ _ hj'₀ =>
  cases hMv with
  | node hEA _ =>
  cases hEA with
  | node _ hT =>
  cases hT with
  | destroy _ R _ hj hlR hj' =>
  rename_i L₀ _ _ _ _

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

  obtain ⟨hℓs, -, hes⟩ := Tbl.supports_lk (Cfg.supports_tbl hsσ) hlR
  have hrs : Supports (↑s : Set 𝔸) r := fun π hπ => by
    have h := hes π hπ
    rw [LockE.smul_free] at h
    exact LockE.free.inj h
  have hθℓ : θ' ℓ = θ ℓ := hsA ℓ hℓs
  have hθr : θ' • r = θ • r := hrs.smul_eq_of_eqOn hθ's
  have hT' : θ' • σr.toTbl = θ • σr.toTbl := congrArg Cfg.toTbl hθ'σ
  set n : 𝔸 := θ ℓ with hn
  set bd : FinPerm 𝔸 := bdPerm pre with hbd

  have hjx₀ : Join (θ' • L₀) (cell W n (LCell.full false (θ' • R₀)))
      ((Env.liberal M sem E F).part x.env) := by
    have h := NomSepAlg.join_smul θ' hj₀
    rw [smul_cell, hθℓ, ← hpart', hxo] at h
    exact h
  have hjx' : Join (θ' • L₀) (θ • r) ((Env.liberal M sem E F).part (θ' • o')) := by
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

  have hθlk : (θ • σr).lk.val n = some (θ • (R, LockE.free r)) := FMap.smul_val_of_some θ hlR
  have hθlk' : (θ • σr.withTbl (σr.lkDel ℓ)).lk.val n = none := lkDel_smul_self θ σr.toTbl ℓ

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
      cases h1
  have hxheld : ∀ e, x.pool.lk.val n = some e → e.2.isHeld = true := by
    intro e he
    have h1 := hxheld' (bd • e) (by rw [hbdx, he]; rfl)
    rwa [fta2_isHeld_smul] at h1

  have hσl : σl.lk.val n = some (θ • R, LockE.free (θ • r)) := by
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

  set Hs : Finset 𝔸 := (x.pool.lk.dom \ x.priv).filter fun ℓ =>
    (x.pool.lk.val ℓ).map (fun e => e.2.isHeld) = some false with hHs
  have hshown : (shown x) = markHeld Hs (stripTok x.priv x.prod) := rfl
  have hnH : n ∉ Hs := fun h => by
    obtain ⟨e, he, hf⟩ := Option.map_eq_some_iff.1 (Finset.mem_filter.1 h).2
    rw [hxheld e he] at hf
    cases hf
  have hj1 : Join (markHeld Hs (stripTok x.priv A)) (cell W n (LCell.full false (θ' • R₀)))
      (shown x) := by
    rw [hshown]; exact fty2_shown_split hA hnp hnH

  obtain ⟨zl, hFl⟩ := hat.fitL
  have hsz : Sub (shown x) zl :=
    sub_of_slot (f := σl.part (shown x)) (i := Slot.env) hFl.prod Cfg.env_mem_slots
  have hRθ : θ' • R₀ = θ • R := by
    have h1 := cell_full_sub ((Sub.of_join_right hj1).trans hsz)
    have h2 := hFl.agree.cells n
    rw [h1, show σl.toTbl.lk.val n = σl.lk.val n from rfl, hσl] at h2
    exact congrArg LCell.fml (Option.some.inj h2)
  rw [hRθ] at hj1 hjx₀ hA
  have hns : Slot.lock n ∈ σl.slots := Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hσl)
  have hpn : σl.part (shown x) (Slot.lock n) = θ • r := by
    rw [Cfg.part_lock_of hσl]; rfl
  obtain ⟨w, hw⟩ : ∃ w, Join (markHeld Hs (stripTok x.priv A)) (θ • r) w := by
    obtain ⟨e, E', he, hjE, -, hiE⟩ :=
      BigJoin.take2 Cfg.env_mem_slots hns (fun h => by cases h) hFl.prod
    rw [hpn] at hjE
    have hiE' : Join (shown x) E' zl := hiE
    obtain ⟨hf, hf1, -⟩ := join_assoc' hiE' hjE
    obtain ⟨ac, hac, -⟩ := join_xchg hj1 hf1
    exact ⟨ac, hac⟩

  have hrP : Disjoint (tkn (θ • r)) x.priv := by
    have h := hat.slotPriv (Slot.lock n) hns
    rwa [hpn] at h
  have hgv' : Disjoint (supp (𝔸 := 𝔸) (θ • r)) x.env.free := hgv
  have hrF : Disjoint (tkn (θ • r)) x.env.free := hgv'.mono_left (tkn_subset_supp _)
  have hHP : Disjoint Hs x.priv := Finset.disjoint_left.2 fun m hm hmp => by
    rw [hHs, Finset.mem_filter, Finset.mem_sdiff] at hm
    exact hm.1.2 hmp
  have hHA : ∀ m ∈ Hs, ∃ c, A.2.2.1.val m = some c ∧ c.held = false := by
    intro m hm
    have hm0 := hm
    rw [hHs, Finset.mem_filter, Finset.mem_sdiff] at hm
    obtain ⟨⟨-, hmp⟩, hmf⟩ := hm
    obtain ⟨⟨Rm, em⟩, he, hef⟩ := Option.map_eq_some_iff.1 hmf
    cases em with
    | held => simp [LockE.isHeld] at hef
    | free rm =>
      obtain ⟨cl, hcl, hclf⟩ := hI.cpFree m Rm rm he hmp
      have hmn : m ≠ n := fun h => hnH (h ▸ hm0)
      refine ⟨cl, ?_, hclf⟩
      have h1 := (part_join_iff.1 hA).2.2.1 m
      have h2 : (cell W n (LCell.full false (θ • R))).2.2.1.val m = none :=
        FMap.val_eq_none fun h' => hmn (by
          have := mem_tkn_cell h'
          rwa [tkn_cell, Finset.mem_singleton] at this)
      rw [h2] at h1
      rw [← OJoin.none_right_iff.1 h1]
      exact hcl
  obtain ⟨xg, hxg, hshw⟩ := fty2_take_prod hw hrP hHP hHA
  have hprodL : BigJoin (x.pool.part ((Env.liberal M sem E F).part (θ' • o'))) x.pool.slots xg :=
    hAtake hjx' hxg

  have hshown' : (shown ({ x with prod := xg })) = w := hshw
  have hTL : TAct sem σl.toTbl (shown x) (.destroy n (θ • r)) (σl.toTbl.lkDel n) w :=
    TAct.destroy n (θ • R) (θ • r) hj1 hσl hw
  set σl' : Cfg 𝔸 S W Fml Z := σl.withTbl (σl.toTbl.lkDel n) with hσl'
  have hMl : Move sem σl (shown x) (.node (.destroy n (θ • r))) σl' (shown ({ x with prod := xg })) := by
    rw [hshown']
    exact Move.node (EAct.node trivial hTL) (Finset.disjoint_empty_left _)
  have hFl' : Fits sem σl' (shown ({ x with prod := xg })) := by
    rw [hshown']
    exact TAct.fitsAt_env hTL trivial hFl
  have hlbl : (θ' • (MvLbl.node (.destroy ℓ r) : MvLbl 𝔸 W Fml Z)) =
      .node (.destroy n (θ • r)) := by
    show MvLbl.node (.destroy (θ' ℓ) (θ' • r)) = _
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
    (τ' := (θ' • ρ).withTbl (θ' • σr.withTbl (σr.lkDel ℓ)).toTbl)
    (fun m hm => FMap.val_erase_of_ne _ hm)
    (fun m hm => by
      show (θ' • σr.toTbl.lkDel ℓ).lk.val m = (θ • σr.toTbl).lk.val m
      rw [Tbl.smul_lkDel, hT', hθℓ]
      exact FMap.val_erase_of_ne _ hm)
    (by
      show (θ' • σr.toTbl.lkDel ℓ).lk.val n = (σl.lk.erase n).val n
      rw [Tbl.smul_lkDel, hT', hθℓ]
      show ((θ • σr.toTbl).lk.erase n).val n = _
      rw [FMap.val_erase_self, FMap.val_erase_self])
    rfl
    (by
      show (θ' • σr.toTbl.lkDel ℓ).th = (θ • σr.toTbl).th
      rw [Tbl.smul_lkDel, hT']
      rfl)

  have htkw : tkn w ⊆ tkn (shown x) ∪ tkn (θ • r) := by
    rw [tkn_join hw, tkn_join hj1]
    exact Finset.union_subset_union Finset.subset_union_left (Finset.Subset.refl _)
  have htkxg : tkn xg ⊆ tkn x.prod ∪ tkn (θ • r) := by
    rw [tkn_join hxg, tkn_join hA]
    exact Finset.union_subset_union Finset.subset_union_left (Finset.Subset.refl _)
  have hslot : ∀ i ∈ σl'.slots, i ∈ σl.slots ∧
      tkn (σl'.part (shown ({ x with prod := xg })) i) ⊆ tkn (σl.part (shown x) i) ∪ tkn (θ • r) := by
    intro i hi
    rw [hσl', Cfg.slots_lkDel] at hi
    obtain ⟨hil, hi'⟩ := Finset.mem_erase.1 hi
    refine ⟨hi', ?_⟩
    rw [hσl', Cfg.part_lkDel, Function.update_of_ne hil]
    by_cases hie : i = .env
    · subst hie
      have hsub := htkw
      rw [← hshown'] at hsub
      exact hsub
    · rw [Cfg.part_env σl (shown x), Function.update_of_ne hie]
      exact Finset.subset_union_left
  have hσl'm : ∀ m φ e, σl'.lk.val m = some (φ, e) → σl.lk.val m = some (φ, e) := by
    intro m φ e h
    have hm : m ≠ n := fun hm => by
      rw [hm] at h
      have h0 : σl'.lk.val n = none := FMap.val_erase_self _ _
      rw [h0] at h
      cases h
    rw [← FMap.val_erase_of_ne _ hm]
    exact h
  rw [hlbl]
  refine ⟨⟨?_, ?_⟩, fun _ => ⟨xg, σl.toTbl.lkDel n, hprodL, hMl, hFl', htbl, ?_⟩⟩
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
      { tkFree := (Finset.disjoint_union_left.2 ⟨hat.tkFree, hrF⟩).mono_left htkxg
        slotFree := fun i hi => (Finset.disjoint_union_left.2
          ⟨hat.slotFree i (hslot i hi).1, hrF⟩).mono_left (hslot i hi).2
        slotPriv := fun i hi => (Finset.disjoint_union_left.2
          ⟨hat.slotPriv i (hslot i hi).1, hrP⟩).mono_left (hslot i hi).2
        privLk := fun m φ e h => hat.privLk m φ e (hσl'm m φ e h)
        privTh := fun m φ e h => hat.privTh m φ e h
        cpHeld := fun m R₁ h1 h2 R' e h3 => hat.cpHeld m R₁ h1 h2 R' e (hσl'm m R' e h3)
        privTk := by
          rw [tkn_join hjx']
          have h0 := hat.privTk
          rw [tkn_join hjx₀] at h0
          exact Finset.disjoint_union_left.2 ⟨(Finset.disjoint_union_left.1 h0).1, hrP⟩
        keyTbl := by
          have hk := hat.keyFree
          simp only [Finset.disjoint_union_left] at hk
          refine Finset.disjoint_union_left.2 ⟨?_, hk.1.1.1.2⟩
          refine hk.1.1.1.1.2.mono_left ?_
          show (σl.lk.erase n).dom ⊆ σl.lk.dom
          rw [FMap.dom_erase]
          exact Finset.erase_subset _ _
        stop := fun _ _ h => by cases h }

end

end SSA.V7f394f5c.SC.Pool
