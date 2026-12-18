module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KRet.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KMergeB
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

theorem BStep.proof_merge_names {X : Type u} {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
    (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    {σ σ₁ σ₁' σ₂ σ₂' : Cfg 𝔸 S W Fml X} {g g₁ g₁' z : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    {l : MvLbl 𝔸 W Fml X} (hb : BStep M sem σ₂ s B N l σ₂')
    (hside' : BigJoin (σ₂'.part g) σ₂'.slots g₁') (hmv : Move sem σ₁ g₁ l σ₁' g₁')
    (hfit₁ : Fits sem σ₁' g₁') (hsp : Split σ σ₁ σ₂) (hside : BigJoin (σ₂.part g) σ₂.slots g₁)
    (hF : FitsAt sem σ g z) (hdz : Disjoint B (supp z.1)) :
    ∃ σ' N' N₀, Step M sem σ g s B N' σ' ∧ Split σ' σ₁' σ₂' ∧ BStep M sem σ₂ s B N₀ l σ₂' ∧
      N₀ ⊆ N ∧ N₀ ⊆ N' ∧ N' ⊆ N₀ ∪ supp z.1 := by
  cases hb with
  | @base k v κ p g₀ w _ _ b w' h' hs₂ hnf hjw hact hjw' hdv hN =>
    obtain ⟨rfl, -⟩ := hmv.quiet_inv
    have hs := hsp.pool.right hs₂
    have hn₁ := hsp.pool.left_none hs₂
    have hk₁ := hsp.tokL s (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some hs₂))
    have hsp' := hsp.setThr_right hn₁ hk₁ (κ b) (h', p.2)
    obtain ⟨z', hF₁'⟩ := hfit₁
    have hprod' := (hsp'.prod_iff hside').2 hF₁'.prod
    obtain ⟨e, he, hpe⟩ := Cfg.take_thr hF.prod hs
    obtain ⟨e', he', hpe'⟩ := Cfg.take_thr hprod' (FMap.val_insert_self _ _ _)
    obtain rfl := (Cfg.setThr_others.1 he').func he
    have hb₀ : BStep M sem σ₂ s B (supp b ∪ supp h') .quiet (σ₂.setThr s (κ b) (h', p.2)) :=
      BStep.base hs₂ hnf hjw hact hjw' hdv (Finset.Subset.refl _)
    obtain ⟨O, hO, hmem, hBsub, hBw⟩ := hact
    have hze : supp (𝔸 := 𝔸) z.1 = supp p.1 ∪ supp e'.1 := hW _ _ _ hpe.1
    have hze' : supp (𝔸 := 𝔸) z'.1 = supp h' ∪ supp e'.1 := hW _ _ _ hpe'.1
    have hBe : Disjoint B (supp e'.1) := hdz.mono_right (by rw [hze]; exact Finset.subset_union_right)
    obtain ⟨O₂, hO₂, hmem₂⟩ := (hM ⟨k, v⟩).move hnf hjw hO hmem hBsub
      (by rw [ActSig.supp_act]; exact hdv) hBw hjw' hpe.1 hpe'.1 hBe
    have hBsub' : B ⊆ supp (b, z'.1) := by
      intro a ha
      have h1 := hBsub ha
      have h2 : a ∉ supp w := Finset.disjoint_left.1 hBw ha
      rw [supp_prod, hW _ _ _ hjw'] at h1
      rw [hW _ _ _ hjw] at h2
      rw [supp_prod, hze']
      simp only [Finset.mem_union] at h1 h2 ⊢
      tauto
    refine ⟨_, _, _, Step.base hs he hpe ⟨O₂, hO₂, hmem₂, hBsub', hdz⟩ hpe'.1, hsp', hb₀, hN,
      ?_, ?_⟩
    · rw [supp_prod, hze']
      intro a ha
      simp only [Finset.mem_union] at ha ⊢
      tauto
    · rw [supp_prod, hze', hze]
      intro a ha
      simp only [Finset.mem_union] at ha ⊢
      tauto
  | @fork P Q κ p pc pp pp' a T₀ T₀' hs₂ hP hpc hsplit hap hao h₀ =>
    have hb₀ := BStep.fork (M := M) hs₂ hP hpc hsplit hap hao h₀
    obtain ⟨T', hact, hnew, rfl⟩ := hmv.node_inv
    have hs := hsp.pool.right hs₂
    have hn₁ := hsp.pool.left_none hs₂
    have hk₁ := hsp.tokL s (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some hs₂))
    obtain ⟨z₁, hF₁'⟩ := hfit₁
    have haz : a ∉ z.2.2.2.dom := hact.fork_fresh (hsp.fitsAt_left hside hF) hF₁'.prod
    have hka₁ : σ₁.tok.val a = none := hsp.tok_left_none hF.prod haz
    cases hact with
    | node hl _ => exact hl.elim
    | fork _ _ hact₁ hj₁ =>
      obtain ⟨R, -, hpR⟩ := Cfg.take_thr hside hs₂
      have hsub : Sub pp g₁ := Sub.trans ⟨pc, hsplit⟩ (Sub.of_join_left hpR)
      have hact' : TAct sem σ.toTbl pp (.fork a Q) T' pp' := by
        rw [← hsp.tbl]
        exact h₀.restrict hact₁ hsub
      have hnew' : a ∉ σ₁.pool.dom ∪ σ₁.out.dom := Finset.disjoint_singleton_left.1 hnew
      rw [Finset.mem_union, not_or] at hnew'
      have ha : a ∉ σ.pool.dom := fun hm => (hsp.pool.mem_dom.1 hm).elim hnew'.1 hap
      have hao' : a ∉ σ.out.dom := fun hm => (hsp.out.mem_dom.1 hm).elim hnew'.2 hao
      have ha₁ : σ₁.pool.val a = none := FMap.not_mem_dom_iff.1 hnew'.1
      exact ⟨_, _, _, Step.fork hs hP hpc hsplit ha hao' hact' hF.prod haz,
        (((hsp.setThr_right ha₁ hka₁ _ _).withTbl T').setThr_right hn₁ hk₁ _ _).setTok_right
          ha₁ (FMap.not_mem_dom_iff.1 hnew'.2) hka₁ Q, hb₀, Finset.Subset.refl _,
        Finset.Subset.refl _, Finset.subset_union_left⟩
  | @stop κ p Qf hs₂ htok₂ hpQ =>
    have hb₀ := BStep.stop (M := M) hs₂ htok₂ hpQ
    obtain ⟨T', hact, -, rfl⟩ := hmv.node_inv
    have hs := hsp.pool.right hs₂
    have hn₁ := hsp.pool.left_none hs₂
    have hk₁ := hsp.tokL s (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some hs₂))
    have htok : σ.tok.val s = some Qf := hsp.tok.right htok₂
    obtain ⟨R, hR, hpR⟩ := Cfg.take_thr hside hs₂
    obtain ⟨r, hr, hjr⟩ := Cfg.bigJoin_dropTok s (Cfg.prod_dropThr.2 hR)
    rw [Cfg.tokPart_of (σ := σ₂.dropThr s) htok₂] at hjr
    have e := hside'.func hr
    subst e
    cases hact with
    | node hl _ => exact hl.elim
    | stop _ Q' _ hj₁ hth₁ hact₁ =>
      obtain ⟨Q'', hth'', -, -, hT⟩ := hact₁.stop_inv
      obtain rfl : Q' = Q'' := (Prod.mk.inj (Option.some.inj (hth₁.symm.trans hth''))).1
      obtain rfl : Q' = Qf := Excl.mk.inj (Option.some.inj
        ((runTok_sub ⟨_, hj₁⟩).symm.trans (Cfg.tok_whole hside htok₂)))
      have hth : σ.th.val s = some (Q', .running) := by rw [← hsp.th_left]; exact hth₁
      have hT' : σ.toTbl.thIns s (Q', .stopped p) = T' := by rw [hT, hsp.tbl]
      have hst : Step M sem σ g s ∅ ∅ (((σ.withTbl T').dropThr s).dropTok s) := by
        rw [← hT']
        exact Step.stop hs htok hth hpQ
      exact ⟨_, _, _, hst, ((hsp.withTbl T').dropThr_right hn₁).dropTok_right hk₁, hb₀,
        Finset.Subset.refl _, Finset.Subset.refl _, Finset.subset_union_left⟩
    | gone _ Q' _ hj₁ hth₁ hq =>
      obtain rfl : Q' = Qf := Excl.mk.inj (Option.some.inj
        ((runTok_sub ⟨_, hj₁⟩).symm.trans (Cfg.tok_whole hside htok₂)))
      obtain rfl := join_func (join_comm hjr) hj₁
      obtain rfl : p = emp := join_cancel hpR (join_comm (join_emp _))
      have hth : σ.th.val s = none := by rw [← hsp.th_left]; exact hth₁
      exact ⟨_, _, _, Step.stopRest hs htok hpQ hth (join_comm (join_emp σ.rest)),
        ((hsp.dropThr_right hn₁).setRest_right hsp.rest).dropTok_right hk₁, hb₀,
        Finset.Subset.refl _, Finset.Subset.refl _, Finset.subset_union_left⟩
  | @stopRest κ p r' Qf hs₂ htok₂ hpQ hpr₂ =>
    have hb₀ := BStep.stopRest (M := M) hs₂ htok₂ hpQ hpr₂
    obtain ⟨T', hact, -, rfl⟩ := hmv.node_inv
    have hs := hsp.pool.right hs₂
    have hn₁ := hsp.pool.left_none hs₂
    have hsm₂ := FMap.mem_dom_of_eq_some hs₂
    have hk₁ := hsp.tokL s (Finset.mem_union_left _ hsm₂)
    have htok : σ.tok.val s = some Qf := hsp.tok.right htok₂
    have hside₀ : BigJoin (((σ₂.dropThr s).setRest r').part g) ((σ₂.dropThr s).setRest r').slots
        g₁ := by
      rw [Cfg.slots_setRest, Cfg.slots_dropThr, Cfg.part_setRest, Cfg.part_dropThr,
        Function.update_comm (by simp : Slot.thr s ≠ Slot.rest)]
      exact bigJoin_merge (i := Slot.thr s) (j := Slot.rest) (Cfg.thr_mem_slots.2 hsm₂)
        Cfg.rest_mem_slots (by simp) hside (by rw [Cfg.part_thr_of hs₂]; exact hpr₂)
    obtain ⟨r, hr, hjr⟩ := Cfg.bigJoin_dropTok s hside₀
    rw [Cfg.tokPart_of (σ := (σ₂.dropThr s).setRest r') htok₂] at hjr
    have e := hside'.func hr
    subst e
    cases hact with
    | node hl _ => exact hl.elim
    | gone _ Q' _ hj₁ hth₁ hq =>
      obtain ⟨r'', hr''⟩ := bigJoin_join (i := Slot.thr s) (j := Slot.rest)
        (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some hs)) Cfg.rest_mem_slots (by simp) hF.prod
      rw [Cfg.part_thr_of hs] at hr''
      obtain ⟨pr₂, hpr₂', hj⟩ := join_assoc' hr'' (join_comm hsp.rest)
      obtain rfl := join_func hpr₂ hpr₂'
      exact ⟨_, _, _, Step.stopRest hs htok hpQ (by rw [← hsp.th_left]; exact hth₁) hr'',
        ((hsp.dropThr_right hn₁).setRest_right (join_comm hj)).dropTok_right hk₁, hb₀,
        Finset.Subset.refl _, Finset.Subset.refl _, Finset.subset_union_left⟩
    | stop _ Q' _ hj₁ hth₁ hact₁ =>
      obtain ⟨Q'', hth'', -, hjp, hT⟩ := hact₁.stop_inv
      obtain rfl : Q' = Q'' := (Prod.mk.inj (Option.some.inj (hth₁.symm.trans hth''))).1
      obtain rfl : Q' = Qf := Excl.mk.inj (Option.some.inj
        ((runTok_sub ⟨_, hj₁⟩).symm.trans (Cfg.tok_whole hside htok₂)))
      obtain rfl := join_cancel hj₁ (join_comm hjr)
      obtain rfl : p = emp := join_cancel hjp (join_comm (join_emp _))
      obtain rfl := join_func hpr₂ (join_comm (join_emp σ₂.rest))
      have hth : σ.th.val s = some (Q', .running) := by rw [← hsp.th_left]; exact hth₁
      have hT' : σ.toTbl.thIns s (Q', .stopped emp) = T' := by rw [hT, hsp.tbl]
      have hst : Step M sem σ g s ∅ ∅ (((σ.withTbl T').dropThr s).dropTok s) := by
        rw [← hT']
        exact Step.stop hs htok hth hpQ
      exact ⟨_, _, _, hst, ((hsp.withTbl T').dropThr_right hn₁).dropTok_right hk₁, hb₀,
        Finset.Subset.refl _, Finset.Subset.refl _, Finset.subset_union_left⟩
  | @ret x p hs₂ =>
    have hb₀ := BStep.ret (M := M) (sem := sem) hs₂
    obtain ⟨rfl, -⟩ := hmv.quiet_inv
    have hs := hsp.pool.right hs₂
    have hn₁ := hsp.pool.left_none hs₂
    have hk₁ := hsp.tokL s (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some hs₂))
    have ho₁ : σ₁'.out.val s = none := FMap.not_mem_dom_iff.1 fun hm =>
      Finset.disjoint_left.1 hF.out (FMap.mem_dom_of_eq_some hs) (hsp.out_sub_left hm)
    exact ⟨_, _, _, Step.ret hs, (hsp.dropThr_right hn₁).putOut_right ho₁ hk₁ x p, hb₀,
      Finset.Subset.refl _, Finset.Subset.refl _, Finset.subset_union_left⟩
  | @node c c' p p' l₀ _ _ T₀ T₀' hs₂ hn h₀ =>
    have hb₀ := BStep.node (M := M) hs₂ hn h₀
    obtain ⟨T', hact, -, rfl⟩ := hmv.node_inv
    have hs := hsp.pool.right hs₂
    have hn₁ := hsp.pool.left_none hs₂
    have hk₁ := hsp.tokL s (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some hs₂))
    obtain ⟨R, -, hpR⟩ := Cfg.take_thr hside hs₂
    have hact' : TAct sem σ.toTbl p l₀ T' p' := by
      rw [← hsp.tbl]
      exact h₀.restrict (hact.tact_of_plain hn.plain) (Sub.of_join_left hpR)
    exact ⟨_, _, _, Step.of_nodeOf hs hn hact', (hsp.withTbl T').setThr_right hn₁ hk₁ _ _, hb₀,
      Finset.Subset.refl _, Finset.Subset.refl _, Finset.subset_union_left⟩

theorem proof_mergeMoveOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (Y Z : Type u)
    [Nominal 𝔸 Y] [Nominal 𝔸 Z] : MergeMoveOk M sem Y Z := by
  intro hW hM _ _ _ E₀ _ d F₀ u v r' D acc hR _ hvD hmove
  obtain ⟨Du, σ, q⟩ := u
  obtain ⟨D₁, σ₁, σ₂, g₁, q₀⟩ := v
  obtain ⟨ρ₁, hP, hJ, hDD, hsubD, hG, hpids⟩ := hR
  simp only at hP hJ hDD hsubD hG hpids hvD hmove
  cases hJ with
  | mk hsp hside hfit hsub hids =>
  obtain ⟨z₀, hF₀⟩ := hfit
  cases hmove with
  | @mk _ _ σ₁' _ x' B N l z hF hm hmv hfit₁ hd =>
  have hF₁ : FitsAt sem σ₁ g₁ z := hF
  have hmv₀ : Move sem σ₁ g₁ l σ₁' x'.2.1 := hmv
  have hFu : FitsAt sem σ (E₀.part q) z := hsp.fitsAt_of_left hside hF₀.out (hP.fitsAt hF₁)
  have hD₁ : D₁ ⊆ Du ∪ supp z.1 := hsubD z hFu
  have hdu : Disjoint B (Du ∪ supp z.1) :=
    hd.mono_right (Finset.union_subset_union_left (hDD.trans hvD))
  have hdv : Disjoint B (D₁ ∪ supp z.1) := hd.mono_right (Finset.union_subset_union_left hvD)
  have hpids' : ∀ N' : Finset 𝔸, σ₁'.pool.dom ∪ σ₁'.out.dom ⊆ D₁ ∪ N' ∪ supp z.1 := by
    intro N' a ha
    rw [hmv₀.ids.1] at ha
    exact Finset.subset_union_left (Finset.subset_union_left (hpids
      ((Finset.mem_union.1 ha).elim (Finset.mem_union_left _)
        fun h => Finset.mem_union_right _ (hmv₀.ids.2 h))))
  rcases hm with ⟨hr, hacc⟩ | ⟨l₀, hl, hbe⟩
  · cases hr with
    | @resume _ _ _ _ s y r o _ _ _ =>
      obtain ⟨_, _, _, _, hl'⟩ := hmv₀.rel hP
      exact hl'.not_cont.elim
    | @thr _ _ _ _ _ l₀ hl hbt =>
      cases hbt with
      | @mk _ σ₂' _ g₁' _ s _ _ _ hbs hside' =>
      obtain ⟨l', ρ₁', hmY, hP', hl'⟩ := hmv₀.rel hP
      obtain rfl := lrel_noRes_func hl hl'
      obtain ⟨z₁, hz₁⟩ := hfit₁
      have hfitρ : Fits sem ρ₁' g₁' := ⟨z₁, hP'.fitsAt hz₁⟩
      obtain ⟨σ', N', N₀, hs', hsp', hb₀, hN₀, hN₀', hN'⟩ :=
        BStep.proof_merge_names hW hM hbs hside' hmY hfitρ hsp hside hFu
          (hd.mono_right Finset.subset_union_right)
      have hstep : (sys M sem E₀).step (Du, σ, q) (Du ∪ N' ∪ supp z.1, σ', q) :=
        EStep.mk hFu hs' hdu
      have hmr : (E₀.resume M sem d F₀).move (σ₂, g₁, q) B N₀ l acc (σ₂', g₁', q) :=
        Or.inl ⟨RsThr.thr hl (BsThr.mk hb₀ hside'), hacc⟩
      have hv : (sys M sem (E₀.resume M sem d F₀)).move (D₁, σ₁, (σ₂, g₁, q)) acc
          (D₁ ∪ N₀ ∪ supp z.1, σ₁', (σ₂', g₁', q)) :=
        EMove.mk (part := (E₀.resume M sem d F₀).part)
          (mv := fun q B N l q' => (E₀.resume M sem d F₀).move q B N l acc q') hF hmr hmv
          ⟨z₁, hz₁⟩ hdv
      have hvu : D₁ ∪ N₀ ∪ supp z.1 ⊆ Du ∪ N' ∪ supp z.1 :=
        Finset.union_subset (Finset.union_subset
          (hD₁.trans (Finset.union_subset_union_left Finset.subset_union_left))
          (hN₀'.trans (Finset.subset_union_right.trans Finset.subset_union_left)))
          Finset.subset_union_right
      have huv : Du ∪ N' ∪ supp z.1 ⊆ D₁ ∪ N₀ ∪ supp z.1 :=
        Finset.union_subset (Finset.union_subset
          (hDD.trans (Finset.subset_union_left.trans Finset.subset_union_left))
          (hN'.trans (Finset.union_subset
            (Finset.subset_union_right.trans Finset.subset_union_left)
            Finset.subset_union_right)))
          Finset.subset_union_right
      have hids₂ : σ₂'.pool.dom ∪ σ₂'.out.dom ⊆ D₁ ∪ N₀ ∪ supp z.1 :=
        hb₀.ids.trans ((Finset.union_subset_union_left hids).trans Finset.subset_union_left)
      have hr' : D₁ ∪ N₀ ∪ supp z.1 ⊆ D ∪ N ∪ supp z.1 :=
        Finset.union_subset_union_left (Finset.union_subset_union hvD hN₀)
      exact ⟨_, _, Or.inl hstep, Or.inr ⟨acc, hv⟩, ⟨ρ₁', hP',
        JRel.mk hsp' hside' (hs'.fits ⟨z, hFu⟩) (Finset.Subset.refl _) hids₂, huv,
        fun z'' _ => hvu.trans Finset.subset_union_left, hG.step hstep, hpids' N₀⟩, hr', rfl⟩
  · obtain ⟨l', ρ₁', hmY, hP', hl'⟩ := hmv₀.rel hP
    obtain rfl := lrel_noRes_func hl hl'
    have hsame : D₁ ∪ N ∪ supp z.1 ⊆ Du ∪ N ∪ supp z.1 ∧ Du ∪ N ∪ supp z.1 ⊆ D₁ ∪ N ∪ supp z.1 :=
      ⟨Finset.union_subset (Finset.union_subset
          (hD₁.trans (Finset.union_subset_union_left Finset.subset_union_left))
          (Finset.subset_union_right.trans Finset.subset_union_left)) Finset.subset_union_right,
        Finset.union_subset_union_left (Finset.union_subset_union_left hDD)⟩
    have hmr : (E₀.resume M sem d F₀).move (σ₂, g₁, q) B N l acc x' := Or.inr ⟨_, hl, hbe⟩
    have hv : (sys M sem (E₀.resume M sem d F₀)).move (D₁, σ₁, (σ₂, g₁, q)) acc
        (D₁ ∪ N ∪ supp z.1, σ₁', x') :=
      EMove.mk (part := (E₀.resume M sem d F₀).part)
        (mv := fun q B N l q' => (E₀.resume M sem d F₀).move q B N l acc q') hF hmr hmv hfit₁ hdv
    have hids' : σ₂.pool.dom ∪ σ₂.out.dom ⊆ D₁ ∪ N ∪ supp z.1 :=
      hids.trans (Finset.subset_union_left.trans Finset.subset_union_left)
    cases hbe with
    | @env _ _ g₁' _ q' _ _ _ _ hmE hnew hok hside' =>
      obtain ⟨σ', hmv', hsp'⟩ := hmY.merge_env hok hnew hsp hside hside'
      obtain ⟨z', hz'⟩ := hfit₁
      have hF' := hsp'.fitsAt_of_left hside' (hmv'.out_disj hF₀.out) (hP'.fitsAt hz')
      have hmu : (sys M sem E₀).move (Du, σ, q) acc (Du ∪ N ∪ supp z.1, σ', q') :=
        EMove.mk hFu hmE hmv' ⟨z', hF'⟩ hdu
      exact ⟨_, _, Or.inr ⟨acc, hmu⟩, Or.inr ⟨acc, hv⟩, ⟨ρ₁', hP',
        JRel.mk hsp' hside' ⟨z', hF'⟩ (Finset.Subset.refl _) hids', hsame.2,
        fun _ _ => hsame.1.trans Finset.subset_union_left, hG.move hmu, hpids' N⟩,
        Finset.union_subset_union_left (Finset.union_subset_union_left hvD), rfl⟩
    | @take _ _ _ q' _ _ _ s x r r'' hmE ho₂ hr hj hside' =>
      obtain ⟨rfl, -⟩ := hmY.quiet_inv
      have hsm₂ : s ∈ σ₂.out.dom := FMap.mem_dom_of_eq_some ho₂
      have hsp' := (hsp.dropOut_right (hsp.out.left_none ho₂)).dropTok_right
        (hsp.tokL s (Finset.mem_union_right _ hsm₂))
      rw [hsp.tok_right_out hsm₂] at hmE
      rw [hsp.tokPart_right_out hsm₂] at hr
      obtain ⟨z', hz'⟩ := hfit₁
      have hF' := hsp'.fitsAt_of_left hside'
        (hF₀.out.mono_right (Finset.erase_subset _ _)) (hP'.fitsAt hz')
      have hmu : (sys M sem E₀).move (Du, σ, q) acc (Du ∪ N ∪ supp z.1, (σ.dropOut s).dropTok s, q') :=
        EMove.mk hFu hmE (Move.cont (hsp.out.right ho₂) hr hj) ⟨z', hF'⟩ hdu
      refine ⟨_, _, Or.inr ⟨acc, hmu⟩, Or.inr ⟨acc, hv⟩, ⟨ρ₁', hP',
        JRel.mk hsp' hside' ⟨z', hF'⟩ (Finset.Subset.refl _) ?_, hsame.2,
        fun _ _ => hsame.1.trans Finset.subset_union_left, hG.move hmu, hpids' N⟩,
        Finset.union_subset_union_left (Finset.union_subset_union_left hvD), rfl⟩
      exact (Finset.union_subset_union (Finset.Subset.refl _) (Finset.erase_subset _ _)).trans
        hids'

end

end SSA.V76b54c82.SC.Pool
