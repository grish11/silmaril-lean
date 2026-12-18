module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeOldG.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeOldGA.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdEnvNodeOldC.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdThrRelD.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvNodeOldGA
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt markHeld stripTok)
open _root_.SSA.V0ec8184a.SC.Pool (lib_part_smul)
open _root_.SSA.V13afee2b.SC.Pool (ftr_cell_unheld)
open _root_.SSA.V15c66f83.SC.Pool (backTbl_lk backTbl_sel_lk lkIns_smul_self)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt bdPerm lib_part_supports tkn tkn_subset_of_join)
open _root_.SSA.V35c1ddb8.SC.Pool (BackTbl tkn_subset_of_supports)
open _root_.SSA.V3d458426.SC.Pool (fwdp_eact)
open _root_.SSA.V6807f849.SC.Pool (tkn_cell tkn_join)
open _root_.SSA.V76b54c82.SC.Pool (fog_rest_share fog_shown_give fog_sub_unheld fonIsRel ftr2_fml_shown
  ftr2_shown_join ftr2_tbl_at shC_join_right)
open _root_.SSA.Vc314fd3e.SC.Pool (LzSt.noFree)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
  {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}

theorem FonLblOk.proof_mono {P₁ P₂ : SSA.Pool.Lbl 𝔸 W Fml → Prop} (h : FonLblOk P₁ M sem E own G Rs F τz d Jr)
    (hP : ∀ l, P₂ l → P₁ l) : FonLblOk P₂ M sem E own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' q q' B N lab z Dl σl acc hp
  exact h H θ pre gh x D σr σr' q q' B N lab z Dl σl acc (hP lab hp)

theorem proof_fonRelease (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FonLblOk fonIsRel M sem E own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' q q' B N lab z Dl σl acc hP hat hfit hm hq _hlb _hacc hMv
    hF hB _hck _hgv hne _hfr
  cases lab with
  | fork _ _ => exact hP.elim
  | stop _ _ => exact hP.elim
  | join _ _ => exact hP.elim
  | newlock _ _ _ => exact hP.elim
  | acquire _ _ => exact hP.elim
  | detach _ => exact hP.elim
  | destroy _ _ => exact hP.elim
  | release ℓ pR =>
  have hsem := H.back.semEq
  obtain ⟨ρ, g, o⟩ := q
  obtain ⟨ρ', g', o'⟩ := q'
  simp only at hq
  subst ρ'
  simp only at hMv hF hne hfit ⊢
  cases hm with
  | env _ _ hok hprod =>
  obtain ⟨T₀, T₀', hE₀⟩ := hok
  cases hE₀ with
  | node _ hT₀ =>
  cases hT₀ with
  | release _ cl _ hh hj _ hpR hj0 hj1 =>
  obtain ⟨p₀, p₁, hj, hj0, hj1⟩ : ∃ p₀ p₁ : Part 𝔸 W Fml,
      Join p₀ (cell W ℓ cl) ((Env.liberal M sem E F).part o) ∧ Join pR p₁ p₀ ∧
      Join p₁ (cell W ℓ (cl.setHeld false)) ((Env.liberal M sem E F).part o') :=
    ⟨_, _, hj, hj0, hj1⟩
  cases hMv with
  | node hEA _ =>
  cases hEA with
  | node _ hT =>
  cases hT with
  | release _ cl' _ _ _ hlk' _ _ _ =>

  rcases hat.phase with ⟨hp0, -⟩ | ⟨-, -, hI⟩
  · exact absurd hp0 hne
  have hxo : θ • o = x.env := hat.env.symm
  have hpart : ∀ q : (Env.liberal M sem E F).Q,
      (Env.liberal M sem E F).part (θ • q) = θ • (Env.liberal M sem E F).part q :=
    fun q => lib_part_smul θ q
  set gLx : Part 𝔸 W Fml := (Env.liberal M sem E F).part x.env with hgLx
  set gLx' : Part 𝔸 W Fml := (Env.liberal M sem E F).part (θ • o') with hgLx'
  set n : 𝔸 := θ ℓ with hn

  have hjx : Join (θ • p₀) (cell W n (θ • cl)) gLx := by
    have h := NomSepAlg.join_smul θ hj
    rw [smul_cell] at h
    rw [hgLx, ← hxo, hpart]
    exact h
  have hj0x : Join (θ • pR) (θ • p₁) (θ • p₀) := NomSepAlg.join_smul θ hj0
  have hj1x : Join (θ • p₁) (cell W n ((θ • cl).setHeld false)) gLx' := by
    have h := NomSepAlg.join_smul θ hj1
    rw [smul_cell] at h
    rw [hgLx', hpart]
    exact h
  have hhθ : (θ • cl).held = true := hh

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
    exact ShClause.slot hat.cpShare m R r h1 h2) hfree
  obtain ⟨V, hV, hcV⟩ := join_assoc (join_comm hjx) hgR
  obtain ⟨A, hA, hrA⟩ := join_assoc hj0x hV
  have hsubc : Sub (cell W n (θ • cl)) x.prod := Sub.of_join_left hcV
  obtain ⟨cz, hcz, -⟩ := cell_sub hsubc
  have hflip := ftr_cell_unheld (join_comm hcV) hhθ hcz
  set Kz : Part 𝔸 W Fml :=
    (x.prod.1, x.prod.2.1, x.prod.2.2.1.insert n (cz.setHeld false), x.prod.2.2.2) with hKz
  obtain ⟨Au, hAu, hrAu⟩ := join_assoc hrA hflip
  obtain ⟨bc, hbc, hRbc⟩ := join_assoc (join_comm hA) hAu
  obtain rfl : bc = gLx' := join_func hbc hj1x
  have hprodL : BigJoin (x.pool.part gLx') x.pool.slots Au :=
    BigJoin.of_take Cfg.env_mem_slots (Cfg.env_others hRx) (join_comm hRbc)

  have hnL : n ∈ tkn gLx := tkn_subset_of_join (join_comm hjx) (by rw [tkn_cell]; simp)
  have hnx : n ∈ tkn x.prod := tkn_subset_of_join hgR hnL
  have hnp : n ∉ x.priv := fun h => Finset.disjoint_left.1 hat.privTk hnL h
  have hnw : n ∉ x.wait := fun h => Finset.disjoint_left.1 hI.tkWait hnx h
  have hbdn : bdPerm pre n = n :=
    hat.proph.fix (tkn_subset_of_supports hI.seenProd hnx) hnw

  have hL : ((θ • ρ).withTbl (θ • σr).toTbl).lk.val n = some (θ • cl'.fml, LockE.held) := by
    show (θ • σr.lk).val (θ ℓ) = _
    exact FMap.smul_val_of_some θ hlk'
  obtain ⟨hσl, hheld, hpark⟩ := ftr2_tbl_at hat.tbl hbdn hnp hL
  obtain ⟨zl, hzl⟩ := hat.fitL
  have hcfml : (θ • cl).fml = θ • cl'.fml := ftr2_fml_shown hzl hσl hnp hheld hsubc
  have hnHf : n ∉ Hf := fun h => by
    obtain ⟨R, r, h1, -⟩ := hHf_mem n h
    have := hheld _ h1
    cases this

  set f : Part 𝔸 W Fml → Part 𝔸 W Fml := fun g => markHeld Hf (stripTok x.priv g) with hf
  have hsh0 : (shown x) = f x.prod := rfl
  have hcellP : ∀ c : LCell Fml, Disjoint (tkn (cell W n c)) x.priv := fun c => by
    rw [tkn_cell]; exact Finset.disjoint_singleton_left.2 hnp
  have hcellH : ∀ c : LCell Fml, Disjoint (cell W n c).2.2.1.dom Hf := fun c => by
    show Disjoint (FMap.single n c).dom Hf
    rw [FMap.dom_single]; exact Finset.disjoint_singleton_left.2 hnHf
  have hsubV : Sub V x.prod := Sub.of_join_right hcV
  have hsubA : Sub A x.prod := Sub.trans (Sub.of_join_right hrA) hsubV
  have hAsh : ∀ m ∈ Hf, ∃ c, A.2.2.1.val m = some c ∧ c.held = false := by
    intro m hm
    obtain ⟨c, hc, -⟩ := hRsh m hm
    have hs := shC_join_right hA (show (Rx.2.2.1.val m).isSome by rw [hc]; rfl)
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 hs
    exact ⟨c', hc', fog_sub_unheld hsubA (hfree m hm) c' hc'⟩
  have hpRP : Disjoint (tkn (θ • pR)) x.priv :=
    hat.privTk.mono_left (fun a ha =>
      tkn_subset_of_join hjx (tkn_subset_of_join hj0x ha))
  have hS1 : Join (f V) (cell W n (θ • cl)) (shown x) :=
    ftr2_shown_join (join_comm hcV) (hcellP _) (hcellH _)
  have hS2 : Join (f A) (θ • pR) (f V) :=
    fog_shown_give (join_comm hrA) hpRP hHP hAsh fun m hm =>
      fog_sub_unheld hsubV (hfree m hm)
  have hS3 : Join (f A) (cell W n ((θ • cl).setHeld false)) (f Au) :=
    ftr2_shown_join hAu (hcellP _) (hcellH _)
  set x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) := { x with prod := Au } with hx'
  have hsh1 : (shown x') = f Au := rfl

  have hrsem : θ • pR ∈ sem (θ • cl).fml := hsem θ _ _ hpR
  have hσlT : σl.toTbl.lk.val n = some ((θ • cl).fml, .held) := by
    rw [hcfml]; exact hσl
  have hTL : TAct sem σl.toTbl (shown x) (.release n (θ • pR))
      (σl.toTbl.lkIns n ((θ • cl).fml, .free (θ • pR))) (shown x') :=
    TAct.release n (θ • cl) (θ • pR) hhθ hS1 hσlT hrsem (join_comm hS2) hS3
  set Tl' : Tbl 𝔸 W Fml := σl.toTbl.lkIns n ((θ • cl).fml, .free (θ • pR)) with hTl'
  have hMl : Move sem σl (shown x) (θ • (MvLbl.node (.release ℓ pR) : MvLbl 𝔸 W Fml Z))
      (σl.withTbl Tl') (shown x') :=
    Move.node (EAct.node trivial hTL) (Finset.disjoint_empty_left _)
  have hFl' : Fits sem (σl.withTbl Tl') (shown x') := TAct.fitsAt_env hTL trivial hzl

  have htbl : BackTbl (bdPerm pre) ∅ (σl.withTbl Tl') x
      ((θ • ρ).withTbl (θ • σr.withTbl (σr.toTbl.lkIns ℓ (cl'.fml, .free pR))).toTbl) := by
    refine backTbl_lk hat.tbl n (backTbl_sel_lk hat.tbl hnp hL) (fun m hm => ?_) (fun m hm => ?_)
      ?_ rfl rfl
    · show (σl.lk.insert n _).val m = σl.lk.val m
      rw [FMap.val_insert_of_ne _ hm]
    · show (θ • (σr.toTbl.lkIns ℓ (cl'.fml, .free pR))).lk.val m = (θ • σr.toTbl).lk.val m
      rw [Tbl.smul_lkIns]
      show ((θ • σr.toTbl).lk.insert (θ ℓ) _).val m = _
      rw [FMap.val_insert_of_ne _ hm]
    · show (θ • (σr.toTbl.lkIns ℓ (cl'.fml, .free pR))).lk.val (θ ℓ) = (σl.lk.insert n _).val n
      rw [lkIns_smul_self, FMap.val_insert_self, hcfml]
      rfl

  have htkS : tkn (shown x') ⊆ tkn (shown x) := by
    intro a ha
    rw [hsh1, tkn_join hS3, Finset.mem_union] at ha
    rcases ha with ha | ha
    · exact tkn_subset_of_join hS1 (tkn_subset_of_join hS2 ha)
    · rw [tkn_cell] at ha
      rw [Finset.mem_singleton.1 ha]
      exact tkn_subset_of_join (join_comm hS1) (by rw [tkn_cell]; simp)
  have htkR : tkn (θ • pR) ⊆ tkn (shown x) := fun a ha =>
    tkn_subset_of_join hS1 (tkn_subset_of_join (join_comm hS2) ha)
  have hnsl : Slot.lock n ∈ σl.slots :=
    Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hσl)
  have hslot : ∀ i ∈ (σl.withTbl Tl').slots, ∃ j ∈ σl.slots,
      tkn ((σl.withTbl Tl').part (shown x') i) ⊆ tkn (σl.part (shown x) j) := by
    intro i hi
    rw [Cfg.part_lkIns]
    by_cases hil : i = .lock n
    · subst hil
      rw [Function.update_self]
      exact ⟨.env, Cfg.env_mem_slots, htkR⟩
    rw [Function.update_of_ne hil]
    by_cases hie : i = .env
    · subst hie
      exact ⟨.env, Cfg.env_mem_slots, htkS⟩
    · have hi' : i ∈ σl.slots := by
        rw [Cfg.slots_lkIns] at hi
        exact (Finset.mem_insert.1 hi).resolve_left hil
      refine ⟨i, hi', ?_⟩
      rw [Cfg.part_env σl (shown x), Function.update_of_ne hie]

  have hW := H.back.w1
  obtain ⟨s0, -, hs0x, -, hs0w⟩ := hI.libFix
  have hgLs : supp (𝔸 := 𝔸) gLx ⊆ s0 :=
    supp_subset (lib_part_supports (o := (LzSt.noFree x).env) hs0x)
  have hsuppR : supp (𝔸 := 𝔸) (θ • pR) ⊆ supp (𝔸 := 𝔸) gLx := by
    rw [part_W1 hW _ _ _ hjx, part_W1 hW _ _ _ hj0x]
    exact Finset.subset_union_left.trans Finset.subset_union_left
  have hlw : Disjoint ({n} ∪ supp (𝔸 := 𝔸) (θ • pR)) x.wait := by
    refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_singleton_left.2 hnw, ?_⟩
    exact hs0w.mono_left (hsuppR.trans hgLs)

  have htkAu : tkn Au ⊆ tkn x.prod := by
    intro a ha
    have h1 : a ∈ tkn Kz := tkn_subset_of_join (join_comm hrAu) ha
    have h2 : tkn Kz = tkn x.prod := by
      simp only [tkn, Kz, FMap.dom_insert, Finset.insert_eq_of_mem (FMap.mem_dom_of_eq_some hcz)]
    rwa [h2] at h1
  have hpriv := fwdp_eact H.back.tokSame (EAct.node (l := .release n (θ • pR)) trivial hTL) ⟨hat.privLk, hat.privTh⟩
    (P := x.pool.pool.dom) (hat.slotPriv .env Cfg.env_mem_slots) (fun _ _ h => by cases h)
  refine ⟨⟨by delta MvLbl.given; delta Lbl.given; simp, hlw⟩, fun _ => ⟨Au, Tl', hprodL, hMl, hFl', htbl, ?_⟩⟩
  exact
    { tkFree := hat.tkFree.mono_left htkAu
      slotFree := fun i hi => by
        obtain ⟨j, hj, hs⟩ := hslot i hi
        exact (hat.slotFree j hj).mono_left hs
      slotPriv := fun i hi => by
        obtain ⟨j, hj, hs⟩ := hslot i hi
        exact (hat.slotPriv j hj).mono_left hs
      privLk := hpriv.1
      privTh := hpriv.2
      cpHeld := fun ℓ₁ R h1 h2 R' e h3 => by
        by_cases hℓ : ℓ₁ = n
        · subst hℓ
          have h3' : (σl.lk.insert (θ ℓ) ((θ • cl).fml, .free (θ • pR))).val (θ ℓ) =
              some (R', e) := h3
          rw [FMap.val_insert_self] at h3'
          obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h3')
          exact hat.cpHeld _ R h1 h2 _ .held hσlT
        · have h3' : (σl.lk.insert n ((θ • cl).fml, .free (θ • pR))).val ℓ₁ = some (R', e) := h3
          rw [FMap.val_insert_of_ne _ hℓ] at h3'
          exact hat.cpHeld ℓ₁ R h1 h2 R' e h3'
      privTk := by
        refine hat.privTk.mono_left fun a ha => ?_
        rw [tkn_join hj1x, Finset.mem_union] at ha
        rcases ha with ha | ha
        · exact tkn_subset_of_join hjx (tkn_subset_of_join (join_comm hj0x) ha)
        · rw [tkn_cell, Finset.mem_singleton] at ha
          rw [ha]; exact hnL
      keyTbl := by
        have hk := hat.keyFree
        simp only [Finset.disjoint_union_left] at hk
        refine Finset.disjoint_union_left.2 ⟨?_, hk.1.1.1.2⟩
        refine hk.1.1.1.1.2.mono_left ?_
        show (σl.lk.insert n _).dom ⊆ σl.lk.dom
        rw [FMap.dom_insert, Finset.insert_eq_of_mem (FMap.mem_dom_of_eq_some hσl)]
      stop := fun _ _ h => by cases h }

end

end SSA.V7f394f5c.SC.Pool
