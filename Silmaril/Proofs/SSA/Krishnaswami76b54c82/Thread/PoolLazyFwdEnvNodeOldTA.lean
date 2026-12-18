module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeOldT.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeOldTA.Defs
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrDesC.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvNodeOldTA
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt markHeld stripTok)
open _root_.SSA.V0ec8184a.SC.Pool (lib_part_smul)
open _root_.SSA.V15c66f83.SC.Pool (SelLk backTbl_lk lkDel_smul_self)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt bdPerm tkn tkn_subset_of_join)
open _root_.SSA.V35c1ddb8.SC.Pool (tkn_subset_of_supports)
open _root_.SSA.V6807f849.SC.Pool (mem_tkn_cell sub_of_slot tkn_cell tkn_join)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] in
theorem proof_fot_slot_tkn_del {X : Type u} {σ : Cfg 𝔸 S W Fml X} {n : 𝔸} {e : Fml × LockE (Part 𝔸 W Fml)}
    {g g' : Part 𝔸 W Fml} (hn : σ.lk.val n = some e) (hg : tkn g' ⊆ tkn g ∪ tkn e.2.part) :
    ∀ i ∈ (σ.withTbl (σ.toTbl.lkDel n)).slots, i ∈ σ.slots ∧
      tkn ((σ.withTbl (σ.toTbl.lkDel n)).part g' i) ⊆
        tkn (σ.part g i) ∪ tkn (σ.part g .env) ∪ tkn (σ.part g (.lock n)) := by
  intro i hi
  rw [Cfg.slots_lkDel] at hi
  obtain ⟨hil, hi'⟩ := Finset.mem_erase.1 hi
  refine ⟨hi', ?_⟩
  rw [Cfg.part_lkDel, Cfg.part_env σ g g', Function.update_of_ne hil]
  have hpl : σ.part g (.lock n) = e.2.part := Cfg.part_lock_of hn
  by_cases hie : i = .env
  · subst hie
    rw [Function.update_self, hpl]
    intro a ha
    rcases Finset.mem_union.1 (hg ha) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by rw [Cfg.part_env σ g g]; simpa using h))
    · exact Finset.mem_union_right _ h
  · rw [Function.update_of_ne hie]
    exact Finset.subset_union_left.trans Finset.subset_union_left

theorem proof_fotDestroy (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FonLblOk fotIsDes M sem E own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' q q' B N lab z Dl σl acc hP hat _hfit hm hq _hlb _hacc hMv _hF _hB
    hck _hgv hne _hfr
  cases lab with
  | fork _ _ => exact hP.elim
  | stop _ _ => exact hP.elim
  | join _ _ => exact hP.elim
  | newlock _ _ _ => exact hP.elim
  | detach _ => exact hP.elim
  | release _ _ => exact hP.elim
  | acquire _ _ => exact hP.elim
  | destroy ℓ r =>
  obtain ⟨ρ, g, o⟩ := q
  obtain ⟨ρ', g', o'⟩ := q'
  simp only at hq
  subst ρ'
  simp only at hMv hne hck ⊢
  cases hm with
  | env _ _ hok _hprod =>
  obtain ⟨T₀, T₀', hE₀⟩ := hok
  cases hE₀ with
  | node _ hT₀ =>
  cases hT₀ with
  | destroy _ R _ hj _hlT hj' =>
  rename_i p₀
  cases hMv with
  | node hEA _ =>
  cases hEA with
  | node _ hT =>
  cases hT with
  | destroy _ R' _ hjR hlR _hjR' =>
  set σr' : Cfg 𝔸 S W Fml Zr := σr.withTbl (σr.toTbl.lkDel ℓ) with hσr'd
  obtain ⟨-, hI⟩ := hat.ftb_inv hne

  have hgL : Sub ((Env.liberal M sem E F).part o) g :=
    sub_of_slot (f := ρ.part ((Env.liberal M sem E F).part o)) (i := Slot.env) hat.prodR
      Cfg.env_mem_slots
  have hRR : R' = R := by
    have h2 := cell_full_sub ((Sub.of_join_right hj).trans hgL)
    have h3 := cell_full_sub (Sub.of_join_right hjR)
    rw [h2] at h3
    exact (congrArg LCell.fml (Option.some.inj h3)).symm
  subst hRR
  set n : 𝔸 := θ ℓ with hn
  set bd : FinPerm 𝔸 := bdPerm pre with hbd
  set gLx : Part 𝔸 W Fml := (Env.liberal M sem E F).part x.env with hgLx
  set gLx' : Part 𝔸 W Fml := (Env.liberal M sem E F).part (θ • o') with hgLx'
  have hxo : θ • o = x.env := hat.env.symm
  have hpart : ∀ q : (Env.liberal M sem E F).Q,
      (Env.liberal M sem E F).part (θ • q) = θ • (Env.liberal M sem E F).part q :=
    fun q => lib_part_smul θ q
  have hjl : Join (θ • p₀) (cell W n (LCell.full false (θ • R'))) gLx := by
    have h := NomSepAlg.join_smul θ hj; rw [smul_cell] at h
    rw [hgLx, ← hxo, hpart]; exact h
  have hj'l : Join (θ • p₀) (θ • r) gLx' := by
    have h := NomSepAlg.join_smul θ hj'
    rw [hgLx', hpart]; exact h

  obtain ⟨Fr, hFr, hjFr⟩ := Cfg.take_env hI.prodOk
  have hjFr' : Join gLx Fr x.prod := hjFr
  have hmemL : n ∈ tkn gLx := tkn_subset_of_join (join_comm hjl) (by rw [tkn_cell]; simp)
  have hmem : n ∈ tkn x.prod := tkn_subset_of_join hjFr' hmemL
  have hnp : n ∉ x.priv := fun h => Finset.disjoint_left.1 hat.privTk hmemL h
  have hbdn : bd n = n :=
    hat.proph.fix (tkn_subset_of_supports hI.seenProd hmem)
      (Finset.disjoint_left.1 hI.tkWait hmem)

  have hσr' : (θ • σr').lk.val n = none := by
    show (θ • σr.toTbl.lkDel ℓ).lk.val (θ ℓ) = none
    exact lkDel_smul_self θ _ ℓ
  have hθlk : (θ • σr).lk.val n = some (θ • (R', LockE.free r)) := FMap.smul_val_of_some θ hlR
  have hxheld : ∀ e, (bd • x.pool).lk.val n = some e → e.2.isHeld = true := by
    intro e he
    obtain ⟨R₀, e₀⟩ := e
    cases e₀ with
    | held => rfl
    | free r' =>
      have h := hck n R₀ r' he hnp
      rw [hσr', hθlk] at h
      cases h
  have hbdx : ∀ e, x.pool.lk.val n = some e → (bd • x.pool).lk.val n = some (bd • e) := by
    intro e he
    show (bd • x.pool.lk).val n = _
    rw [FMap.smul_val, FinPerm.inv_apply_of_fixes hbdn, he]
    rfl
  have hyheld : ∀ e, x.pool.lk.val n = some e → e.2.isHeld = true := by
    intro e he
    have := hxheld _ (hbdx e he)
    rwa [fta2_isHeld_smul] at this

  have hσl : σl.lk.val n = some (θ • R', LockE.free (θ • r)) := by
    have h := hat.tbl.lk n
    have h' : (θ • σr).lk.val n = _ := h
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
      rw [ite_eq_right (by rintro (h1 | h1); exacts [hnp h1, by rw [hxheld e hc] at h1; cases h1])] at h'
      exact h'.symm
  have hpky : n ∉ x.park.2.2.1.dom := fun h => by
    obtain ⟨-, R₀, hR₀⟩ := hI.deadLk n h
    rw [hσl] at hR₀
    cases hR₀

  obtain ⟨A, hA1, hA2⟩ := join_assoc (join_comm hjl) hjFr'
  have hA2' : Join A (cell W n (LCell.full false (θ • R'))) x.prod := join_comm hA2
  set Hs : Finset 𝔸 := (x.pool.lk.dom \ x.priv).filter fun ℓ =>
    (x.pool.lk.val ℓ).map (fun e => e.2.isHeld) = some false with hHs
  have hnH : n ∉ Hs := fun h => by
    obtain ⟨e, he, hf⟩ := Option.map_eq_some_iff.1 (Finset.mem_filter.1 h).2
    rw [hyheld e he] at hf
    cases hf
  have hshx : (shown x) = markHeld Hs (stripTok x.priv x.prod) := rfl
  have hj1 : Join (markHeld Hs (stripTok x.priv A)) (cell W n (LCell.full false (θ • R')))
      (shown x) := by
    rw [hshx]; exact fty2_shown_split hA2' hnp hnH

  obtain ⟨zl, hFl⟩ := hat.fitL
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
  have hrF : Disjoint (tkn (θ • r)) x.env.free := by
    have h := hat.slotFree (Slot.lock n) hns
    rwa [hpn] at h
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
      have h1 := (part_join_iff.1 hA2').2.2.1 m
      have h2 : (cell W n (LCell.full false (θ • R'))).2.2.1.val m = none :=
        FMap.val_eq_none fun h' => hmn (by
          have := mem_tkn_cell h'
          rwa [tkn_cell, Finset.mem_singleton] at this)
      rw [h2] at h1
      rw [← OJoin.none_right_iff.1 h1]
      exact hcl
  obtain ⟨xg, hxg, hshw⟩ := fty2_take_prod hw hrP hHP hHA
  obtain ⟨v, hv1, hv2⟩ := join_xchg hA1 hxg
  obtain rfl := join_func hj'l hv1
  have hprodL : BigJoin (x.pool.part gLx') x.pool.slots xg :=
    BigJoin.of_take Cfg.env_mem_slots (Cfg.env_others hFr) hv2

  have hshown' : (shown ({ x with prod := xg } : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))) = w :=
    hshw
  have hTL : TAct sem σl.toTbl (shown x) (.destroy n (θ • r)) (σl.toTbl.lkDel n) w :=
    TAct.destroy n (θ • R') (θ • r) hj1 hσl hw
  have hlbl : (θ • (MvLbl.node (.destroy ℓ r) : MvLbl 𝔸 W Fml Z)) =
      MvLbl.node (.destroy n (θ • r)) := rfl
  set σl' : Cfg 𝔸 S W Fml Z := σl.withTbl (σl.toTbl.lkDel n) with hσl'
  have hMl : Move sem σl (shown x) (θ • (MvLbl.node (.destroy ℓ r) : MvLbl 𝔸 W Fml Z)) σl'
      (shown ({ x with prod := xg } : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))) := by
    rw [hshown', hlbl]
    exact Move.node (EAct.node trivial hTL) (Finset.disjoint_empty_left _)
  have hFl' : Fits sem σl'
      (shown ({ x with prod := xg } : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))) := by
    rw [hshown']
    exact TAct.fitsAt_env hTL trivial hFl

  have hK : Supports (↑Dl : Set 𝔸) σl := hat.knownL.pool
  have hrsupp : ∀ {s₁ : Finset 𝔸}, Supports (↑s₁ : Set 𝔸) σl → n ∈ s₁ ∧ supp (θ • r) ⊆ s₁ := by
    intro s₁ hs₁
    obtain ⟨h1, -, h3⟩ := Tbl.supports_lk (Cfg.supports_tbl hs₁) hσl
    refine ⟨h1, supp_subset fun π hπ => ?_⟩
    have h := h3 π hπ
    rw [LockE.smul_free] at h
    exact LockE.free.inj h
  have hw0 : Disjoint (MvLbl.node (.destroy n (θ • r)) : MvLbl 𝔸 W Fml Z).names x.wait := by
    obtain ⟨sc, hsc, hscw⟩ := hI.conf
    obtain ⟨h1, h2⟩ := hrsupp hsc
    have hd : Disjoint sc x.wait := (Finset.disjoint_union_right.1 hscw).1
    exact Finset.disjoint_union_left.2 ⟨Finset.disjoint_singleton_left.2 fun h =>
      Finset.disjoint_left.1 hd h1 h, hd.mono_left h2⟩
  have hsel : SelLk bd ∅ x n := by
    refine ⟨fun e he hc => ?_, fun _ hc => ?_⟩
    · rcases hc with hc | hc
      · exact hnp hc
      · rw [hxheld e he] at hc; cases hc
    · rcases hc with hc | hc
      · exact Finset.notMem_empty _ hc
      · exact hpky hc
  refine ⟨⟨by rw [hlbl]; exact (hrsupp hK).2, by rw [hlbl]; exact hw0⟩, fun _ =>
    ⟨xg, σl.toTbl.lkDel n, hprodL, hMl, hFl', ?_, ?_⟩⟩
  ·
    have htbl0 := backTbl_lk hat.tbl n hsel
      (σ' := σl')
      (τ' := (θ • ρ).withTbl (θ • σr').toTbl)
      (fun m hm => by
        show (σl.lk.erase n).val m = σl.lk.val m
        exact FMap.val_erase_of_ne _ hm)
      (fun m hm => by
        show (θ • σr.toTbl.lkDel ℓ).lk.val m = (θ • σr.toTbl).lk.val m
        rw [Tbl.smul_lkDel]
        exact FMap.val_erase_of_ne _ hm)
      (by
        show (θ • σr.toTbl.lkDel ℓ).lk.val n = (σl.lk.erase n).val n
        rw [lkDel_smul_self, FMap.val_erase_self]) rfl rfl
    exact ⟨htbl0.lk, htbl0.th⟩
  ·
    have hwt : tkn w ⊆ tkn (shown x) ∪ tkn (θ • r) := by
      rw [tkn_join hw]
      intro a ha
      rcases Finset.mem_union.1 ha with ha | ha
      · exact Finset.mem_union_left _ (tkn_subset_of_join hj1 ha)
      · exact Finset.mem_union_right _ ha
    have hslot := proof_fot_slot_tkn_del (σ := σl) (g := (shown x)) (g' := w) hσl hwt
    have hpl : σl.part (shown x) (.lock n) = θ • r := hpn
    have hshF : Disjoint (tkn (shown x)) x.env.free := hat.slotFree .env Cfg.env_mem_slots
    have hshP : Disjoint (tkn (shown x)) x.priv := hat.slotPriv .env Cfg.env_mem_slots
    have hgt : tkn gLx' ⊆ tkn gLx ∪ tkn (θ • r) := by
      rw [tkn_join hj'l]
      intro a ha
      rcases Finset.mem_union.1 ha with ha | ha
      · exact Finset.mem_union_left _ (tkn_subset_of_join hjl ha)
      · exact Finset.mem_union_right _ ha
    have hxgt : tkn xg ⊆ tkn x.prod ∪ tkn (θ • r) := by
      rw [tkn_join hxg]
      intro a ha
      rcases Finset.mem_union.1 ha with ha | ha
      · exact Finset.mem_union_left _ (tkn_subset_of_join hA2' ha)
      · exact Finset.mem_union_right _ ha
    have hlkv : ∀ m φ e, σl'.lk.val m = some (φ, e) → σl.lk.val m = some (φ, e) := by
      intro m φ e h
      by_cases hm : m = n
      · subst hm
        have h' : σl'.lk.val (θ ℓ) = none := FMap.val_erase_self _ _
        rw [h'] at h
        cases h
      · rw [← FMap.val_erase_of_ne _ hm]; exact h
    exact
      { tkFree := Finset.disjoint_of_subset_left hxgt
          (Finset.disjoint_union_left.2 ⟨hat.tkFree, hrF⟩)
        slotFree := fun i hi => by
          obtain ⟨hi', hsub⟩ := hslot i hi
          rw [hshown']
          refine Finset.disjoint_of_subset_left hsub (Finset.disjoint_union_left.2
            ⟨Finset.disjoint_union_left.2 ⟨hat.slotFree i hi', hshF⟩, by rw [hpl]; exact hrF⟩)
        slotPriv := fun i hi => by
          obtain ⟨hi', hsub⟩ := hslot i hi
          rw [hshown']
          refine Finset.disjoint_of_subset_left hsub (Finset.disjoint_union_left.2
            ⟨Finset.disjoint_union_left.2 ⟨hat.slotPriv i hi', hshP⟩, by rw [hpl]; exact hrP⟩)
        privLk := fun m φ e h => hat.privLk m φ e (hlkv m φ e h)
        privTh := fun m φ e h => hat.privTh m φ e h
        cpHeld := fun ℓ₀ R₀ h1 h2 R₁ e h3 => hat.cpHeld ℓ₀ R₀ h1 h2 R₁ e (hlkv ℓ₀ R₁ e h3)
        privTk := Finset.disjoint_of_subset_left hgt
          (Finset.disjoint_union_left.2 ⟨hat.privTk, hrP⟩)
        keyTbl := by
          have hk := hat.keyFree
          simp only [Finset.disjoint_union_left] at hk
          have hd : σl'.lk.dom ⊆ σl.lk.dom := by
            show (σl.lk.erase n).dom ⊆ _
            rw [FMap.dom_erase]
            exact Finset.erase_subset _ _
          show Disjoint (σl'.lk.dom ∪ σl.th.dom) _
          exact Finset.disjoint_union_left.2 ⟨hk.1.1.1.1.2.mono_left hd, hk.1.1.1.2⟩
        stop := fun _ _ h => by cases h }

end

end SSA.V76b54c82.SC.Pool
