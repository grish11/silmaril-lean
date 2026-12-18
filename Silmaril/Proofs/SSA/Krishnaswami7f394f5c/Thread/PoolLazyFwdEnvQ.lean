module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwd.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyPreKeep.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdKey.Thms
public import Silmaril.SSA.KrishnaswamiForwardNames.Thread.PoolLazyFwdKey.Thms
public import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdEnvQ.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvQ
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.Named.liberal Env.liberal LibSt)
open _root_.SSA.V086d6bf5.SC.Pool (fwdk_keys_of fwdk_slotFree_env)
open _root_.SSA.V15c66f83.SC.Pool (bigJoin_cfg0_eq cfg0 cfg0_smul fitsAt_round lazy_move_start_env
  shown_start_eq tkn_congr)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt LzSt.start tkn)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V76b54c82.SC.Pool (FwdHyp PreLink.of_mem PreStart.move)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn LibSt.noFree RoundPool)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_fwdEnv_E_quiet_start (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    {start : Prop}
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop)
    (H : FwdHyp M sem E own G Rs F τz d Jr) (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸))
    (gh : BkGh 𝔸) (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml Zr) (q q' : (Env.goOn M sem E F d).Q)
    (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml Zr) (z : Part 𝔸 W Fml)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) (acc : Bool)
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) l)
    (hfit : FitsAt sem σr q.2.1 z) (hl : LRel NoRes lb (.quiet : MvLbl 𝔸 W Fml Y))
    (hm : BsEnv sem (Env.liberal M sem E F) q B N .quiet acc q')
    (hq1 : q'.1 = q.1)
    (hbs : BsEnv sem E (q.2.2.pool, q.2.2.prod, q.2.2.env) B N .quiet acc
      (q'.2.2.pool, q'.2.2.prod, q'.2.2.env))
    (hfree : q'.2.2.free = q.2.2.free) (hpriv : q'.2.2.priv = q.2.2.priv)
    (hpool0 : q'.2.2.pool = q.2.2.pool)
    (hMv : Move sem σr q.2.1 lb σr' q'.2.1) (hF : Fits sem σr' q'.2.1)
    (hB : Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1))
    (hstart : q.1.pool = FMap.empty) :
    FwdMoveTo M sem E own G Rs F τz d θ pre x start D q B N lb acc True
      (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l := by
  have hW := H.back.w1
  have hsem := H.back.semEq
  have hNE := H.back.named
  obtain ⟨ρ, g, o⟩ := q
  obtain ⟨ρ', g', o'⟩ := q'
  simp only at hq1 hbs hfree hpriv hpool0 hMv hF hstart hfit
  obtain ⟨Dl, σ, ql⟩ := l
  have hql : ql = Sum.inl x := hat.st
  subst hql

  cases hl
  cases hMv with
  | quiet hgq =>

  have hm0 := hm
  cases hm0 with
  | @take _ _ _ _ _ _ _ s _ _ _ _ hout _ _ _ =>
    have h1 := congrArg (fun σ : Cfg 𝔸 S W Fml Y => σ.out.val s) hq1
    simp only [Cfg.dropTok, Cfg.dropOut, FMap.val_erase_self, hout] at h1
    exact absurd h1 (by simp)
  | env hlibmv _ hok hprod =>
  clear hq1

  obtain ⟨op, opr, oe, ofr, opv⟩ := o
  obtain ⟨op', opr', oe', ofr', opv'⟩ := o'
  simp only at hbs hfree hpriv hpool0
  subst hfree hpriv
  have hbs0 := hbs
  cases hbs0 with
  | @take _ _ _ _ _ _ _ s _ _ _ _ hout _ _ _ =>
    have h1 := congrArg (fun σ : Cfg 𝔸 S W Fml Y => σ.out.val s) hpool0
    simp only [Cfg.dropTok, Cfg.dropOut, FMap.val_erase_self, hout] at h1
    exact absurd h1 (by simp)
  | env hEmv _ hEok hbj =>
  have hNB : N = B := H.tight _ _ _ _ _ _ hEmv
  subst hNB

  rcases hat.phase with ⟨-, gx, sn, hx, hgx, hP⟩ | ⟨hne, -⟩
  swap
  · exact absurd hstart hne
  have hρ : ρ = cfg0 S Y := hat.rest_cfg0 hx
  subst hρ

  have hpre : pre = [] := by
    rcases pre with _ | ⟨b, pre⟩
    · rfl
    · have h := hat.proph.wait b List.mem_cons_self
      rw [hx] at h
      simp [LzSt.start] at h
  subst hpre
  generalize he : x.env = e at hx hgx hP
  subst hx
  subst hgx
  clear he
  set lib := Env.liberal M sem E F with hlibdef
  have libN : lib.Named G := Env.Named.liberal hW H.back.pers H.back.equiv H.back.noInv hsem hNE H.fEq

  obtain ⟨s, hsD, hsσ, hsq, hsθ⟩ := hat.names
  have hso : Supports (↑s : Set 𝔸) (⟨op, opr, oe, ofr', opv'⟩ : LibSt 𝔸 S W Fml Y E.Q) :=
    fun π hπ => congrArg (fun q : (Env.goOn M sem E F d).Q => q.2.2) (hsq π hπ)
  have hGDl : G ⊆ Dl := hP.seen.2.1.trans hP.seen.1
  have hGD : G ⊆ D := hat.gKnown
  obtain ⟨zl, hzl⟩ := hat.fitL
  rw [shown_start_eq] at hzl

  set V : Finset 𝔸 := Dl ∪ supp (𝔸 := 𝔸) zl.1 ∪ e.free with hV
  have hFi : ((↑V : Set 𝔸)ᶜ).Infinite := (Finset.finite_toSet V).infinite_compl
  set A : Finset 𝔸 := D.filter fun a => θ a ∈ Dl with hA
  obtain ⟨θ', hθ'A, hθ'B⟩ := Sys.exists_perm_into θ A N hFi
  have hNA : ∀ a ∈ N, a ∉ A := fun a ha hA' =>
    Finset.disjoint_left.1 hB ha (Finset.mem_union_left _ (Finset.mem_filter.1 hA').1)
  have hNV : Disjoint (N.map θ'.toEmbedding) V := by
    rw [Finset.disjoint_left]
    intro b hb hbV
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hb
    exact hθ'B a ha (hNA a ha) hbV
  have hsA : ∀ a ∈ s, a ∈ A := fun a ha => Finset.mem_filter.2 ⟨hsD ha, hsθ a ha⟩
  have hGA : ∀ a ∈ G, a ∈ A := fun a ha =>
    Finset.mem_filter.2 ⟨hGD ha, by rw [hat.fixG a ha]; exact hGDl ha⟩
  have hθ'G : ∀ a ∈ G, θ' a = a := fun a ha => (hθ'A a (hGA a ha)).trans (hat.fixG a ha)
  have hθ's : ∀ a ∈ (↑s : Set 𝔸), θ' a = θ a := fun a ha => hθ'A a (hsA a ha)
  have hθ'σ : θ' • σr = θ • σr := hsσ.smul_eq_of_eqOn hθ's
  have hθ'o : θ' • (⟨op, opr, oe, ofr', opv'⟩ : LibSt 𝔸 S W Fml Y E.Q) = e :=
    (hso.smul_eq_of_eqOn hθ's).trans hat.env.symm
  subst hθ'o
  set o : LibSt 𝔸 S W Fml Y E.Q := ⟨op, opr, oe, ofr', opv'⟩ with ho
  set o' : LibSt 𝔸 S W Fml Y E.Q := ⟨op, opr', oe', ofr', opv'⟩ with ho'
  set B' : Finset 𝔸 := N.map θ'.toEmbedding with hB'

  have hbs' : BsEnv sem E ((θ' • o).pool, (θ' • o).prod, (θ' • o).env) B' B' .quiet acc
      ((θ' • o').pool, (θ' • o').prod, (θ' • o').env) :=
    hbs.smul hsem hNE hθ'G
  have hEmv' : E.move (θ' • o).env B' B' .quiet acc (θ' • o').env :=
    hNE.move θ' hθ'G _ _ _ _ _ _ hEmv
  have hpart : ∀ q : LibSt 𝔸 S W Fml Y E.Q, lib.part (θ' • q) = θ' • lib.part q :=
    libN.part θ' hθ'G
  have hok0 : (lib.part o').2 = (lib.part o).2 := hok
  have hok' : (lib.part (θ' • o')).2 = (lib.part (θ' • o)).2 := by
    rw [hpart, hpart, Prod.smul_snd, Prod.smul_snd, hok0]
  have hg' : g' = lib.part o' := bigJoin_cfg0_eq (X := Y) hprod
  have htbl : (θ • σr).toTbl = σ.toTbl := hat.tbl_start
  have hfitσ : Fits sem σ (lib.part (θ' • o')) := by
    obtain ⟨w, hw⟩ := hF.smul hsem θ'
    rw [hθ'σ, hg', ← hpart] at hw
    exact ⟨w, fitsAt_round hat.round htbl hw⟩
  have hfr : (θ' • o').free = (θ' • o).free := rfl
  have hpv : (θ' • o').priv = (θ' • o).priv := rfl
  have hd : Disjoint B' (Dl ∪ supp (𝔸 := 𝔸) zl.1) :=
    hNV.mono_right (Finset.subset_union_left)

  have hmove := lazy_move_start_env (M := M) (F := F) (G := G) (Rs := Rs) (sn := sn) hbs' hfr hpv hok' hzl hfitσ hd
  have hmove0 := lazy_move_start_env (M := M) (F := F) (G := G) (Rs := Rs) (sn := sn) (e := (LibSt.noFree (θ' • o)))
    (e' := (LibSt.noFree (θ' • o'))) hbs' rfl rfl hok' hzl hfitσ hd
  have hP' := PreStart.move hW H.back.noInv H.back.pers hNE hP hmove0 rfl

  have hq0 : (MvLbl.quiet : MvLbl 𝔸 W Fml Y).given = ∅ := rfl
  have hmade := libN.made (s ∪ G) o N N .quiet acc o' Finset.subset_union_right
    (hso.mono (by intro a ha; exact Finset.mem_coe.2 (Finset.mem_union_left _ ha))) hlibmv
  rw [hq0, Finset.union_empty] at hmade
  have ho'S : Supports (↑(s ∪ G ∪ N) : Set 𝔸) o' := hmade.1
  have hg'S : Supports (↑(s ∪ G ∪ N) : Set 𝔸) g' := fun π hπ => by
    rw [hg']
    exact (libN.part π (fun a ha => hπ a (by simp [ha])) o').symm.trans
      (congrArg lib.part (ho'S π hπ))
  have hstS : Supports (↑(s ∪ G ∪ N) : Set 𝔸)
      ((cfg0 S Y, g', o') : (Env.goOn M sem E F d).Q) := fun π hπ =>
    Prod.ext (cfg0_smul π) (Prod.ext (hg'S π hπ) (ho'S π hπ))
  have hs'D : s ∪ G ∪ N ⊆ D ∪ N ∪ supp (𝔸 := 𝔸) z.1 := by
    intro a ha
    simp only [Finset.mem_union] at ha ⊢
    rcases ha with (ha | ha) | ha
    · exact Or.inl (Or.inl (hsD ha))
    · exact Or.inl (Or.inl (hGD ha))
    · exact Or.inl (Or.inr ha)
  have hnames : ∃ s₀ : Finset 𝔸, s₀ ⊆ D ∪ N ∪ supp (𝔸 := 𝔸) z.1 ∧ Supports (↑s₀ : Set 𝔸) σr ∧
      Supports (↑s₀ : Set 𝔸) ((cfg0 S Y, g', o') : (Env.goOn M sem E F d).Q) ∧
      ∀ a ∈ s₀, θ' a ∈ Dl ∪ B' ∪ supp (𝔸 := 𝔸) zl.1 := by
    refine ⟨s ∪ G ∪ N, hs'D, hsσ.mono
      (Finset.coe_subset.2 (Finset.subset_union_left.trans Finset.subset_union_left)), hstS, ?_⟩
    intro a ha
    simp only [Finset.mem_union] at ha ⊢
    rcases ha with (ha | ha) | ha
    · exact Or.inl (Or.inl (by rw [hθ'A a (hsA a ha)]; exact hsθ a ha))
    · exact Or.inl (Or.inl (by rw [hθ'G a ha]; exact hGDl ha))
    · exact Or.inl (Or.inr (Finset.mem_map_of_mem _ ha))

  have hlib : ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) (θ' • o').pool ∧
      Supports (↑s₀ : Set 𝔸) (θ' • o').env ∧ Disjoint s₀ (θ' • o').free := by
    obtain ⟨s₁, hs₁p, hs₁e, hs₁f⟩ := hat.libFree
    have hm1 := hNE.made (s₁ ∪ G) (θ' • o).env B' B' .quiet acc (θ' • o').env
      Finset.subset_union_right
      (hs₁e.mono (by intro a ha; exact Finset.mem_coe.2 (Finset.mem_union_left _ ha))) hEmv'
    rw [hq0, Finset.union_empty] at hm1
    refine ⟨s₁ ∪ G ∪ B', hs₁p.mono
      (Finset.coe_subset.2 (Finset.subset_union_left.trans Finset.subset_union_left)), hm1.1, ?_⟩
    rw [hfr]
    refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨hs₁f, hat.gFree⟩, ?_⟩
    exact hNV.mono_right Finset.subset_union_right
  have htk : Disjoint (tkn (lib.part (θ' • o'))) (θ' • o').free := by
    rw [tkn_congr hok', hfr]; exact hat.tkFree
  have hK : Known (Env.goOn M sem E F d) (D ∪ N ∪ supp (𝔸 := 𝔸) z.1) σr (cfg0 S Y, g', o') :=
    ⟨hat.knownR.env.mono (Finset.subset_union_left.trans Finset.subset_union_left),
      hat.knownR.pool.mono
        (Finset.coe_subset.2 (Finset.subset_union_left.trans Finset.subset_union_left)),
      hstS.mono (by intro a ha; exact Finset.mem_coe.2 (hs'D (Finset.mem_coe.1 ha)))⟩
  have hθg : θ' • g' = lib.part (θ' • o') := by rw [hg', hpart]
  have hR' : RoundPool τz (θ' • σr) σ := by rw [hθ'σ]; exact hat.round
  have htbl' : (θ' • σr).toTbl = σ.toTbl := by rw [hθ'σ]; exact htbl
  refine ⟨θ', [], gh, LzSt.start S Y (lib.part (θ' • o')) (θ' • o') (sn ∪ B'), _, _, hmove,
    LzStepTo.quiet rfl ?_, Relation.ReflTransGen.refl,
    fun a ha hθa => hθ'A a (Finset.mem_filter.2 ⟨ha, hθa⟩), ?_,
    MvRec.start (PreLink.of_mem fun _ hb => absurd hb List.not_mem_nil) fun a ha => ha⟩
  · show (shown (LzSt.start S Y _ _ _ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))).2 =
      (shown (LzSt.start S Y _ _ _ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))).2
    rw [shown_start_eq, shown_start_eq]; exact hok'
  exact fwdAt_start_at gh hθ'G hnames (hGD.trans (Finset.subset_union_left.trans
    Finset.subset_union_left)) rfl hR' htbl' rfl hP' hθg hlib htk hat.gFree
    (fwdk_keys_of hat.keyFree)
    (fwdk_slotFree_env (fun i hi => by
      have := hat.slotFree i hi; rw [shown_start_eq] at this; exact this) htk)
    (by have h := hat.freeSeen; exact h.trans Finset.subset_union_left)
    (Known.move hat.knownL hmove) hK hfitσ hF

end

end SSA.V7f394f5c.SC.Pool
