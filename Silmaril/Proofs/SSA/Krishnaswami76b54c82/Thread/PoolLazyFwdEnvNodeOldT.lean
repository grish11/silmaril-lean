module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeOldB.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeOldT.Defs
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrAcqE.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvNodeOldT
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt markHeld stripTok)
open _root_.SSA.V0ec8184a.SC.Pool (lib_part_smul)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt bdPerm tkn tkn_subset_of_join)
open _root_.SSA.V35c1ddb8.SC.Pool (tkn_subset_of_supports)
open _root_.SSA.V6807f849.SC.Pool (CellFree CellFree.of_sub tkn_cell tkn_emp tkn_join)
open _root_.SSA.Ve2a996fe.SC.Pool (LzSt.shown_cell_nf)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] in
theorem proof_fot_slot_tkn {X : Type u} {σ : Cfg 𝔸 S W Fml X} {n : 𝔸} {e e' : Fml × LockE (Part 𝔸 W Fml)}
    {g g' : Part 𝔸 W Fml} (hn : σ.lk.val n = some e)
    (hg : tkn g' ⊆ tkn g ∪ tkn e.2.part) (he : tkn e'.2.part ⊆ tkn e.2.part) :
    ∀ i ∈ (σ.withTbl (σ.toTbl.lkIns n e')).slots, i ∈ σ.slots ∧
      tkn ((σ.withTbl (σ.toTbl.lkIns n e')).part g' i) ⊆
        tkn (σ.part g i) ∪ tkn (σ.part g .env) ∪ tkn (σ.part g (.lock n)) := by
  intro i hi
  have hnm : Slot.lock n ∈ σ.slots := Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hn)
  rw [Cfg.slots_lkIns, Finset.insert_eq_of_mem hnm] at hi
  refine ⟨hi, ?_⟩
  rw [Cfg.part_lkIns, Cfg.part_env σ g g']
  have hpl : σ.part g (.lock n) = e.2.part := Cfg.part_lock_of hn
  by_cases hil : i = .lock n
  · subst hil
    rw [Function.update_self, hpl]
    exact he.trans Finset.subset_union_right
  · rw [Function.update_of_ne hil]
    by_cases hie : i = .env
    · subst hie
      rw [Function.update_self, hpl]
      intro a ha
      rcases Finset.mem_union.1 (hg ha) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by rw [Cfg.part_env σ g g]; simpa using h))
      · exact Finset.mem_union_right _ h
    · rw [Function.update_of_ne hie]
      exact Finset.subset_union_left.trans Finset.subset_union_left

theorem proof_fotAcquire (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FonLblOk fotIsAcq M sem E own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' q q' B N lab z Dl σl acc hP hat hfit hm hq _hlb _hacc hMv _hF _hB
    hck _hgv hne _hfr
  cases lab with
  | fork _ _ => exact hP.elim
  | stop _ _ => exact hP.elim
  | join _ _ => exact hP.elim
  | newlock _ _ _ => exact hP.elim
  | detach _ => exact hP.elim
  | release _ _ => exact hP.elim
  | destroy _ _ => exact hP.elim
  | acquire ℓ r =>
  have hsem := H.back.semEq
  obtain ⟨ρ, g, o⟩ := q
  obtain ⟨ρ', g', o'⟩ := q'
  simp only at hq
  subst ρ'
  simp only at hMv hne hfit hck ⊢
  cases hm with
  | env _ _ hok _hprod =>
  obtain ⟨T₀, T₀', hE₀⟩ := hok
  cases hE₀ with
  | node _ hT₀ =>
  cases hT₀ with
  | acquire _ cl _ hh hj _hlT hj₁ hj' =>
  rename_i p₀ p₁
  cases hMv with
  | node hEA _ =>
  cases hEA with
  | node _ hT =>
  cases hT with
  | acquire _ cl' _ _hh' _hjR hlR _hj₁R _hjrR =>
  set σr' : Cfg 𝔸 S W Fml Zr := σr.withTbl (σr.toTbl.lkIns ℓ (cl'.fml, LockE.held)) with hσr'd
  obtain ⟨-, hI⟩ := hat.ftb_inv hne
  set n : 𝔸 := θ ℓ with hn
  set bd : FinPerm 𝔸 := bdPerm pre with hbd
  set gLx : Part 𝔸 W Fml := (Env.liberal M sem E F).part x.env with hgLx
  set gLx' : Part 𝔸 W Fml := (Env.liberal M sem E F).part (θ • o') with hgLx'
  have hxo : θ • o = x.env := hat.env.symm
  have hpart : ∀ q : (Env.liberal M sem E F).Q,
      (Env.liberal M sem E F).part (θ • q) = θ • (Env.liberal M sem E F).part q :=
    fun q => lib_part_smul θ q

  have hjl : Join (θ • p₀) (cell W n (θ • cl)) gLx := by
    have h := NomSepAlg.join_smul θ hj; rw [smul_cell] at h
    rw [hgLx, ← hxo, hpart]; exact h
  have hj₁l : Join (θ • p₀) (cell W n ((θ • cl).setHeld true)) (θ • p₁) := by
    have h := NomSepAlg.join_smul θ hj₁; rw [smul_cell] at h; exact h
  have hj'l : Join (θ • p₁) (θ • r) gLx' := by
    have h := NomSepAlg.join_smul θ hj'
    rw [hgLx', hpart]; exact h
  have hhl : (θ • cl).held = false := hh

  obtain ⟨Fr, hFr, hjFr⟩ := Cfg.take_env hI.prodOk
  have hjFr' : Join gLx Fr x.prod := hjFr
  have hmemL : n ∈ tkn gLx := tkn_subset_of_join (join_comm hjl) (by rw [tkn_cell]; simp)
  have hmem : n ∈ tkn x.prod := tkn_subset_of_join hjFr' hmemL
  have hnp : n ∉ x.priv := fun h => Finset.disjoint_left.1 hat.privTk hmemL h
  have hbdn : bd n = n :=
    hat.proph.fix (tkn_subset_of_supports hI.seenProd hmem)
      (Finset.disjoint_left.1 hI.tkWait hmem)

  have hσr' : (θ • σr').lk.val n = some (θ • (cl'.fml, LockE.held)) := by
    show (θ • (σr.toTbl.lkIns ℓ (cl'.fml, .held))).lk.val (θ ℓ) = _
    rw [Tbl.smul_lkIns]
    exact FMap.val_insert_self _ _ _
  have hθlk : (θ • σr).lk.val n = some (θ • (cl'.fml, LockE.free r)) := FMap.smul_val_of_some θ hlR
  have hxheld : ∀ e, (bd • x.pool).lk.val n = some e → e.2.isHeld = true := by
    intro e he
    obtain ⟨R, e₀⟩ := e
    cases e₀ with
    | held => rfl
    | free r' =>
      have h := hck n R r' he hnp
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

  have hσl : σl.lk.val n = some (θ • cl'.fml, LockE.free (θ • r)) := by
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
    obtain ⟨-, R, hR⟩ := hI.deadLk n h
    rw [hσl] at hR
    cases hR

  have hcf : CellFree n x.prod := fta_cellFree_prod hsem hat hne hfit hlR hbdn hpky
  obtain ⟨cz, hcz, -⟩ := cell_sub (Sub.trans (Sub.of_join_right hjl) (Sub.of_join_left hjFr'))
  have hczf : cz.held = false := hcf cz hcz
  set prod₁ : Part 𝔸 W Fml :=
    (x.prod.1, x.prod.2.1, x.prod.2.2.1.insert n (cz.setHeld true), x.prod.2.2.2) with hprod₁
  have hthr₁ : Join (θ • p₁) Fr prod₁ := by
    obtain ⟨xx, hxx, hxc⟩ := join_xchg hjl hjFr'
    have hs' : (θ • cl).held = cz.held := by rw [hczf]; exact hhl
    obtain ⟨yy, hyy, hyE⟩ := join_xchg hxx (cell_flip_part hxc hcz hs' true)
    obtain rfl := join_func hj₁l hyy
    exact hyE

  set Hs : Finset 𝔸 := (x.pool.lk.dom \ x.priv).filter fun ℓ =>
    (x.pool.lk.val ℓ).map (fun e => e.2.isHeld) = some false with hHs
  have hshown : (shown x) = markHeld Hs (stripTok x.priv x.prod) := rfl
  have hnH : n ∉ Hs := fun h => by
    obtain ⟨e, he, hf⟩ := Option.map_eq_some_iff.1 (Finset.mem_filter.1 h).2
    rw [hyheld e he] at hf
    cases hf
  have hshc : (shown x).2.2.1.val n = some cz := by
    rw [LzSt.shown_cell_nf x hyheld hnp, hcz]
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
  have hcfz : CellFree n zl := by
    intro c hc
    have ha := hFl.agree.cells n
    rw [hc] at ha
    change some c = (σl.lk.val n).map _ at ha
    rw [hσl] at ha
    obtain rfl := Option.some.inj ha
    rfl
  have hcfS : CellFree n Sx := CellFree.of_sub (Sub.of_join_left hSz) hcfz
  obtain ⟨ar, har, harS⟩ := join_xchg hjs hjS
  obtain ⟨cS, hcS, -⟩ := cell_sub (Sub.of_join_right harS)
  have hsS : cz.held = cS.held := by rw [hczf, hcfS cS hcS]
  have harS₁ := cell_flip_part harS hcS hsS true
  obtain ⟨w₁, hw₁, hw₁S⟩ := join_xchg har harS₁
  obtain rfl := join_func hjs₁ hw₁

  have hrP : Disjoint (tkn (θ • r)) x.priv := by
    have h := hat.slotPriv (.lock n) (Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hσl))
    rw [Cfg.part_lock_of hσl] at h
    exact h
  have hrF : Disjoint (tkn (θ • r)) x.env.free := by
    have h := hat.slotFree (.lock n) (Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hσl))
    rw [Cfg.part_lock_of hσl] at h
    exact h
  have hHs' : ∀ m ∈ Hs, m ∉ x.priv → ∃ c, prod₁.2.2.1.val m = some c ∧ c.held = false := by
    intro m hm hmP
    have hmn : m ≠ n := fun e => hnH (e ▸ hm)
    obtain ⟨⟨R, e⟩, he, hf⟩ := Option.map_eq_some_iff.1 (Finset.mem_filter.1 hm).2
    cases e with
    | held => cases hf
    | free r'' =>
      obtain ⟨c, hc, hcf'⟩ := hI.cpFree m R r'' he hmP
      exact ⟨c, by rw [hprod₁]; exact (FMap.val_insert_of_ne _ hmn _).trans hc, hcf'⟩
  obtain ⟨xg, hjxg, hxgS⟩ := fta2_lift hrP hHs' hw₁S

  have hpaFr : Join gLx' Fr xg := by
    obtain ⟨v, hv, hpv⟩ := join_assoc hthr₁ hjxg
    obtain ⟨u, hu, huF⟩ := join_assoc' hpv (join_comm hv)
    obtain rfl := join_func hj'l hu
    exact huF
  have hprodL : BigJoin (x.pool.part gLx') x.pool.slots xg :=
    BigJoin.of_take Cfg.env_mem_slots (Cfg.env_others hFr) hpaFr

  set S₁ : Part 𝔸 W Fml := (Sx.1, Sx.2.1, Sx.2.2.1.insert n (cS.setHeld true), Sx.2.2.2) with hS₁
  have hshown' : (shown ({ x with prod := xg } : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))) = S₁ :=
    hxgS
  have hczR : cz.fml = θ • cl'.fml := by
    have hzl : zl.2.2.1.val n = some (LCell.full false (θ • cl'.fml)) := by
      have ha := hFl.agree.cells n
      change zl.2.2.1.val n = (σl.lk.val n).map _ at ha
      rw [hσl] at ha
      exact ha
    exact (cell_sub_full (Sub.trans (Sub.of_join_right hjs) (Sub.of_join_left hjR₀)) hzl).1
  have hσlk : σl.toTbl.lk.val n = some (cz.fml, .free (θ • r)) := by
    rw [hczR]; exact hσl
  have hTL : TAct sem σl.toTbl (shown x) (.acquire n (θ • r)) (σl.toTbl.lkIns n (cz.fml, .held))
      S₁ := TAct.acquire n cz (θ • r) hczf hjs hσlk hjs₁ hw₁S
  have hlbl : (θ • (MvLbl.node (.acquire ℓ r) : MvLbl 𝔸 W Fml Z)) =
      MvLbl.node (.acquire n (θ • r)) := rfl
  set σl' : Cfg 𝔸 S W Fml Z := σl.withTbl (σl.toTbl.lkIns n (cz.fml, .held)) with hσl'
  have hMl : Move sem σl (shown x) (θ • (MvLbl.node (.acquire ℓ r) : MvLbl 𝔸 W Fml Z)) σl'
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
  have hw0 : Disjoint (MvLbl.node (.acquire n (θ • r)) : MvLbl 𝔸 W Fml Z).names x.wait := by
    obtain ⟨sc, hsc, hscw⟩ := hI.conf
    obtain ⟨h1, h2⟩ := hrsupp hsc
    have hd : Disjoint sc x.wait := (Finset.disjoint_union_right.1 hscw).1
    exact Finset.disjoint_union_left.2 ⟨Finset.disjoint_singleton_left.2 fun h =>
      Finset.disjoint_left.1 hd h1 h, hd.mono_left h2⟩
  refine ⟨⟨by rw [hlbl]; exact (hrsupp hK).2, by rw [hlbl]; exact hw0⟩, fun _ =>
    ⟨xg, σl.toTbl.lkIns n (cz.fml, .held), hprodL, hMl, hFl', ?_, ?_⟩⟩
  ·
    refine ⟨fun m => ?_, fun m => ?_⟩
    · by_cases hm : m = n
      · subst hm
        have hL : ((θ • ρ).withTbl (θ • σr').toTbl).lk.val (θ ℓ) = some (cz.fml, LockE.held) := by
          show (θ • σr').lk.val (θ ℓ) = _
          rw [hσr', hczR]
          rfl
        have hR : σl'.lk.val (θ ℓ) = some (cz.fml, LockE.held) := FMap.val_insert_self _ _ _
        rw [hL]
        cases hc : (bd • x.pool).lk.val (θ ℓ) with
        | none =>
          simp only
          rw [ite_eq_right (by rintro (h | h); exacts [Finset.notMem_empty _ h, hpky h]), hR]
        | some e =>
          simp only
          rw [ite_eq_right (by rintro (h | h); exacts [hnp h, by rw [hxheld e hc] at h; cases h]), hR]
      · have hL : ((θ • ρ).withTbl (θ • σr').toTbl).lk.val m =
            ((θ • ρ).withTbl (θ • σr).toTbl).lk.val m := by
          show (θ • (σr.toTbl.lkIns ℓ (cl'.fml, .held))).lk.val m = (θ • σr.toTbl).lk.val m
          rw [Tbl.smul_lkIns]
          exact FMap.val_insert_of_ne _ hm _
        have e1 : σl'.lk.val m = σl.lk.val m := FMap.val_insert_of_ne _ hm _
        rw [hL, e1]
        exact hat.tbl.lk m
    · show (θ • (σr.toTbl.lkIns ℓ (cl'.fml, .held))).th.val m = _
      rw [Tbl.smul_lkIns]
      exact hat.tbl.th m
  ·
    have hS₁t : tkn S₁ ⊆ tkn (shown x) ∪ tkn (θ • r) := by
      rw [tkn_join hw₁S, tkn_join hjs₁, tkn_cell]
      intro a ha
      simp only [Finset.mem_union, Finset.mem_singleton] at ha
      rcases ha with (ha | ha) | ha
      · exact Finset.mem_union_left _ (tkn_subset_of_join hjs ha)
      · subst ha
        exact Finset.mem_union_left _ (tkn_subset_of_join (join_comm hjs) (by rw [tkn_cell]; simp))
      · exact Finset.mem_union_right _ ha
    have hslot := proof_fot_slot_tkn (σ := σl) (g := (shown x)) (g' := S₁)
      (e' := (cz.fml, LockE.held)) hσl hS₁t (by simp [LockE.part, tkn_emp])
    have hpl : σl.part (shown x) (.lock n) = θ • r := Cfg.part_lock_of hσl
    have hpe : σl.part (shown x) .env = (shown x) := rfl
    have hgt : tkn gLx' ⊆ tkn gLx ∪ tkn (θ • r) := by
      rw [tkn_join hj'l, tkn_join hj₁l, tkn_cell]
      intro a ha
      simp only [Finset.mem_union, Finset.mem_singleton] at ha
      rcases ha with (ha | ha) | ha
      · exact Finset.mem_union_left _ (tkn_subset_of_join hjl ha)
      · subst ha; exact Finset.mem_union_left _ hmemL
      · exact Finset.mem_union_right _ ha
    have hxgt : tkn xg = tkn x.prod ∪ tkn (θ • r) := by
      have e1 : tkn prod₁ = tkn x.prod := by
        rw [tkn_join hthr₁, tkn_join hjFr', tkn_join hj₁l, tkn_join hjl, tkn_cell, tkn_cell]
      rw [tkn_join hjxg, e1]
    have hshF : Disjoint (tkn (shown x)) x.env.free := by
      have h := hat.slotFree .env Cfg.env_mem_slots
      exact h
    have hshP : Disjoint (tkn (shown x)) x.priv := hat.slotPriv .env Cfg.env_mem_slots
    exact
      { tkFree := by rw [hxgt]; exact Finset.disjoint_union_left.2 ⟨hat.tkFree, hrF⟩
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
        privLk := fun m φ e h => by
          by_cases hm : m = n
          · subst hm
            have h' : σl'.lk.val (θ ℓ) = some (cz.fml, LockE.held) := FMap.val_insert_self _ _ _
            rw [h'] at h
            obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
            rw [hczR]
            exact hat.privLk _ _ _ hσl
          · exact hat.privLk m φ e (by rw [← FMap.val_insert_of_ne _ hm _]; exact h)
        privTh := fun m φ e h => hat.privTh m φ e h
        cpHeld := fun ℓ₀ R h1 h2 R' e h3 => by
          by_cases hm : ℓ₀ = n
          · subst hm
            have h' : σl'.lk.val (θ ℓ) = some (cz.fml, LockE.held) := FMap.val_insert_self _ _ _
            rw [h'] at h3
            obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h3)
            rw [hczR]
            exact hat.cpHeld _ R h1 h2 _ _ hσl
          · exact hat.cpHeld ℓ₀ R h1 h2 R' e (by rw [← FMap.val_insert_of_ne _ hm _]; exact h3)
        privTk := Finset.disjoint_of_subset_left hgt
          (Finset.disjoint_union_left.2 ⟨hat.privTk, hrP⟩)
        keyTbl := by
          have hk := hat.keyFree
          simp only [Finset.disjoint_union_left] at hk
          have hd : σl'.lk.dom = σl.lk.dom := by
            show (σl.lk.insert n _).dom = _
            rw [FMap.dom_insert, Finset.insert_eq_of_mem (FMap.mem_dom_of_eq_some hσl)]
          show Disjoint (σl'.lk.dom ∪ σl.th.dom) _
          rw [hd]
          exact Finset.disjoint_union_left.2 ⟨hk.1.1.1.1.2, hk.1.1.1.2⟩
        stop := fun _ _ h => by cases h }

end

end SSA.V76b54c82.SC.Pool
