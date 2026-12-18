module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageLink.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStageLinkPf
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt LibSt.supports_iff stripTok tk)
open _root_.SSA.V292a0645.SC.Pool (supports_lzOf)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt LzSt.start LzSt.supports_iff bdPerm bdPerm_apply_of tkn
  tkn_subset_of_join)
open _root_.SSA.V6807f849.SC.Pool (bdPerm_seen tkn_emp tkn_join tkn_runTok tkn_subset_supp)
open _root_.SSA.Ve2a996fe.SC.Pool (LzThr.cont_start)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
private theorem lk_move_cont {X : Type u} [Nominal 𝔸 X] {σ σ' : Cfg 𝔸 S W Fml X}
    {g g' : Part 𝔸 W Fml} {s : 𝔸} {z : X} {r : Part 𝔸 W Fml} {tk : Option Fml}
    (h : Move sem σ g (.cont s z r tk) σ' g') :
    σ.out.val s = some (z, r) ∧ tk = σ.tok.val s ∧ σ' = (σ.dropOut s).dropTok s := by
  generalize hl : (MvLbl.cont s z r tk : MvLbl 𝔸 W Fml X) = l at h
  cases h with
  | quiet => cases hl
  | node => cases hl
  | cont ho _ _ =>
    injection hl with h1 h2 h3 h4
    subst h1 h2 h3 h4
    exact ⟨ho, rfl, rfl⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
private theorem lk_one_eq {X : Type u} [Nominal 𝔸 X] (s : 𝔸) (u : Tree (thrSigF 𝔸 Fml S).R X)
    (r : Part 𝔸 W Fml) (tk : Option Fml) :
    ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml X).setThr s u r).putTok
      s tk = Cfg.one Tbl.nil s u r tk := by
  have hp : (FMap.empty : FMap 𝔸 (Tree (thrSigF 𝔸 Fml S).R X × Part 𝔸 W Fml)).insert s (u, r) =
      FMap.single s (u, r) :=
    FMap.ext_val (funext fun a => by by_cases h : a = s <;> simp [h])
  cases tk with
  | none =>
    have he : (FMap.empty : FMap 𝔸 Fml).erase s = FMap.empty :=
      FMap.ext_val (funext fun a => by by_cases h : a = s <;> simp [h])
    show (⟨Tbl.nil, (FMap.empty : FMap 𝔸 (Tree (thrSigF 𝔸 Fml S).R X × Part 𝔸 W Fml)).insert s
        (u, r), (FMap.empty : FMap 𝔸 Fml).erase s, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml X) =
      ⟨Tbl.nil, FMap.single s (u, r), FMap.empty, FMap.empty, emp⟩
    rw [hp, he]
  | some Q =>
    have he : (FMap.empty : FMap 𝔸 Fml).insert s Q = FMap.single s Q :=
      FMap.ext_val (funext fun a => by by_cases h : a = s <;> simp [h])
    show (⟨Tbl.nil, (FMap.empty : FMap 𝔸 (Tree (thrSigF 𝔸 Fml S).R X × Part 𝔸 W Fml)).insert s
        (u, r), (FMap.empty : FMap 𝔸 Fml).insert s Q, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml X) =
      ⟨Tbl.nil, FMap.single s (u, r), FMap.single s Q, FMap.empty, emp⟩
    rw [hp, he]

private theorem lk_tkn_bigJoin {ι : Type*} [DecidableEq ι] {f : ι → Part 𝔸 W Fml} {s : Finset ι}
    {z : Part 𝔸 W Fml} {P : Finset 𝔸} (h : BigJoin f s z)
    (hf : ∀ i ∈ s, Disjoint (tkn (f i)) P) : Disjoint (tkn z) P := by
  induction h with
  | empty => rw [tkn_emp]; exact Finset.disjoint_empty_left _
  | @insert i s r x _ _ hj ih =>
    rw [tkn_join hj]
    exact Finset.disjoint_union_left.2 ⟨hf i (Finset.mem_insert_self _ _),
      ih fun k hk => hf k (Finset.mem_insert_of_mem hk)⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem lk_tkn_strip (P : Finset 𝔸) (x : Part 𝔸 W Fml) :
    tkn (stripTok P x) ⊆ tkn x ∧ Disjoint (tkn (stripTok P x)) P := by
  refine ⟨fun a ha => ?_, Finset.disjoint_left.2 fun a ha haP => ?_⟩
  · simp only [tkn, stripTok, FMap.without, Finset.mem_union, Finset.mem_sdiff] at ha ⊢
    tauto
  · simp only [tkn, stripTok, FMap.without, Finset.mem_union, Finset.mem_sdiff] at ha
    tauto

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem lk_stop (o : Option Fml) :
    StopOk sem (fun _ => (∅ : Set (Part 𝔸 W Fml))) o := by
  cases o with
  | none => exact fun _ => rfl
  | some Q => exact fun _ => Set.empty_subset _

private theorem lk_smul_one {X : Type u} [Nominal 𝔸 X] (π : FinPerm 𝔸) (T : Tbl 𝔸 W Fml) (t : 𝔸)
    (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) (o : Option Fml) :
    π • (Cfg.one T t c p o : Cfg 𝔸 S W Fml X) = Cfg.one (π • T) (π t) (π • c) (π • p) (π • o) := by
  have ht : π • tokOne t o = tokOne (π t) (π • o) := by
    cases o with
    | none => exact FMap.smul_empty π
    | some Q => exact FMap.smul_single π t Q
  show (⟨π • T, π • FMap.single t (c, p), π • tokOne t o, π • FMap.empty, π • emp⟩ :
    Cfg 𝔸 S W Fml X) = _
  rw [FMap.smul_single, ht, FMap.smul_empty, NomSepAlg.smul_emp]
  rfl

omit [DecidableEq 𝔸] [Infinite 𝔸] in
private theorem lk_sumMap_smul {sd : Finset 𝔸} {τ : A → A'} (hτ : FunSupports (↑sd : Set 𝔸) τ)
    {φ : FinPerm 𝔸} (hφ : ∀ a ∈ sd, φ a = a) (z : Y ⊕ A) :
    Sum.map id τ (φ • z) = φ • Sum.map id τ z := by
  cases z with
  | inl y => rfl
  | inr a =>
    show Sum.inr (τ (φ • a)) = Sum.inr (φ • τ a)
    rw [hτ φ (fun b hb => hφ b hb) a]

theorem proof_linkOk {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'} :
    LinkOk M sem J₀ J' sd c c' τ := by
  intro H hJ₀ E _ own G F hBH hsdG hFeq D σ σ' g z₀ o sn B s z r tk x₁ bs x' av hP hPO hF hm
    hmv hfit hd hK hout hPr hLB hK' hfree hLib
  obtain ⟨-, u, hRs, hpool, henv, hwait, hpriv, hbd, hpark, hseen, hprod, hsupp⟩ :=
    LzThr.cont_start hm
  obtain ⟨z₁, π, ⟨D₀, hGD₀, hmem⟩, hτz, hπ, hu⟩ := hRs
  obtain ⟨hout_s, htk, hσ'⟩ := lk_move_cont hmv
  obtain ⟨pre, hbs, hpr, hBP, hBT, hBL, hJn, hDsub, hfit'⟩ := hLB
  rw [hbd, List.append_nil] at hbs
  subst hbs hσ' htk

  have hDσ : Supports (↑D : Set 𝔸) σ := hP.known.pool
  have hDst : Supports (↑D : Set 𝔸) (LzSt.start S Y g o sn : LzSt 𝔸 S W Fml Y
      (LibSt 𝔸 S W Fml Y E.Q)) :=
    supports_lzOf (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) hP.known.state
  have hDo : Supports (↑D : Set 𝔸) o := (LzSt.supports_iff.1 hDst).2.2.1
  have hoD : o.free ⊆ D := (LibSt.supports_iff.1 hDo).2.2.2.1
  have hGD : G ⊆ D := hP.seen.2.1.trans hP.seen.1
  have hDout : Supports (↑D : Set 𝔸) σ.out := (Cfg.supports_iff.1 hDσ).2.2.1
  have hsD : s ∈ D := FMap.dom_subset_of_supports hDout (FMap.mem_dom_of_eq_some hout_s)
  have hDzr := FMap.supports_val hDout hout_s
  have hDz : supp (𝔸 := 𝔸) z ⊆ D := supp_subset fun φ hφ => congrArg Prod.fst (hDzr φ hφ)
  have hDr : supp (𝔸 := 𝔸) r ⊆ D := supp_subset fun φ hφ => congrArg Prod.snd (hDzr φ hφ)
  have hDtk : supp (𝔸 := 𝔸) (σ.tok.val s) ⊆ D := supp_subset fun φ hφ => by
    rw [Cfg.smul_tok_val, hDσ φ hφ, hφ s hsD]

  have hmemψ : ∀ ψ : FinPerm 𝔸, (∀ a ∈ sd, ψ a = a) → ψ • r = r → ∀ D₁ : Finset 𝔸, D ⊆ D₁ →
      (ψ • z₁, r) ∈ sumPost (Set.univ : Set (Y × Part 𝔸 W Fml)) (Machine.namesPost J₀ D₁) := by
    intro ψ hψ hψr D₁ hD₁
    clear hτz hu
    cases z₁ with
    | inl y => exact trivial
    | inr a =>
      obtain ⟨h1, -⟩ := hmem
      refine ⟨?_, hDr.trans hD₁⟩
      have := hJ₀ ψ hψ a r h1
      rwa [hψr] at this

  have hone : ∀ T : Finset 𝔸, Supports (↑T : Set 𝔸) σ →
      Supports (↑T : Set 𝔸) (Cfg.one ((σ.dropOut s).dropTok s).toTbl s
        (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) r (σ.tok.val s)) := by
    intro T hT
    have hout' : Supports (↑T : Set 𝔸) σ.out := (Cfg.supports_iff.1 hT).2.2.1
    have hzr := FMap.supports_val hout' hout_s
    have hsT : s ∈ T := FMap.dom_subset_of_supports hout' (FMap.mem_dom_of_eq_some hout_s)
    have htT : Supports (↑T : Set 𝔸) σ.toTbl := Cfg.supports_tbl hT
    refine Cfg.supports_iff.2 ⟨htT, FMap.supports_single (Finset.mem_coe.2 hsT)
      (supports_pair (Tree.supports_ret_iff.2 fun φ hφ => congrArg Prod.fst (hzr φ hφ))
        fun φ hφ => congrArg Prod.snd (hzr φ hφ)), FMap.supports_empty,
      fun φ _ => NomSepAlg.smul_emp φ, supports_tokOne (Finset.mem_coe.2 hsT)
        fun Q hQ => supports_iff_supp.2 (Cfg.supports_tok hT hQ).2⟩

  have hBD : Disjoint B D := hd.mono_right Finset.subset_union_left
  have hρfix : ∀ a, a ∈ D → a ∈ x₁.seen → bdPerm bs a = a := fun a haD has =>
    bdPerm_apply_of
      (fun b hb e => Finset.disjoint_left.1 hBD (hwait ▸ hpr.wait b hb) (e ▸ haD))
      (fun b hb e => hpr.seen b hb (e ▸ has))
  have hnm : (MvLbl.cont s z r (σ.tok.val s) : MvLbl 𝔸 W Fml (Y ⊕ A')).names =
      {s} ∪ (supp z ∪ (supp r ∪ supp (σ.tok.val s))) := rfl
  have hlab : ∀ a, a ∈ ({s} ∪ (supp z ∪ (supp r ∪ supp (σ.tok.val s))) : Finset 𝔸) →
      bdPerm bs a = a := by
    intro a ha
    refine hρfix a ?_ ?_
    · simp only [Finset.mem_union, Finset.mem_singleton] at ha
      rcases ha with rfl | ha | ha | ha
      · exact hsD
      · exact hDz ha
      · exact hDr ha
      · exact hDtk ha
    · rw [hseen, hnm]
      exact Finset.mem_union_right _ ha
  have hρs : bdPerm bs s = s := hlab s (by simp)
  have hρz : bdPerm bs • z = z := smul_eq_of_fixes_supp fun a ha => hlab a (by simp [ha])
  have hρr : bdPerm bs • r = r := smul_eq_of_fixes_supp fun a ha => hlab a (by simp [ha])
  have hρtk : bdPerm bs • σ.tok.val s = σ.tok.val s :=
    smul_eq_of_fixes_supp fun a ha => hlab a (by simp [ha])
  have hρG : ∀ a ∈ G, bdPerm bs a = a := fun a ha =>
    hρfix a (hGD ha) (by
      rw [hseen]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (hP.seen.2.1 ha)))

  have hgoEq : FunSupports (↑sd : Set 𝔸) (Tree.go c) :=
    funSupports_elim_ret (FunSupports.dagger H.hcs)
  have hsdD : sd ⊆ D := hsdG.trans hGD
  set D' := D ∪ B ∪ supp (𝔸 := 𝔸) z₀.1 ∪ (bs.map Prod.snd).toFinset with hD'
  have hDD' : D ⊆ D' := Finset.subset_union_left.trans
    (Finset.subset_union_left.trans Finset.subset_union_left)
  have hu₀ : Supports (↑(D ∪ B ∪
      (MvLbl.cont s z r (σ.tok.val s) : MvLbl 𝔸 W Fml (Y ⊕ A')).given) : Set 𝔸) u :=
    hsupp D hGD hDst
  have hgv : (MvLbl.cont s z r (σ.tok.val s) : MvLbl 𝔸 W Fml (Y ⊕ A')).given =
      {s} ∪ (supp z ∪ (supp r ∪ supp (σ.tok.val s))) := rfl
  have hXD : D ∪ B ∪ (MvLbl.cont s z r (σ.tok.val s) : MvLbl 𝔸 W Fml (Y ⊕ A')).given ⊆
      D ∪ B ∪ supp (𝔸 := 𝔸) z₀.1 := by
    intro a ha
    rw [hgv] at ha
    simp only [Finset.mem_union, Finset.mem_singleton] at ha ⊢
    rcases ha with (ha | ha) | rfl | ha | ha | ha
    · exact Or.inl (Or.inl ha)
    · exact Or.inl (Or.inr ha)
    · exact Or.inl (Or.inl hsD)
    · exact Or.inl (Or.inl (hDz ha))
    · exact Or.inl (Or.inl (hDr ha))
    · exact Or.inl (Or.inl (hDtk ha))
  have hwD : x₁.wait ⊆ D ∪ B ∪ supp (𝔸 := 𝔸) z₀.1 := by
    rw [hwait]
    exact Finset.subset_union_right.trans Finset.subset_union_left
  have hρu : Supports (↑D' : Set 𝔸) (bdPerm bs • u) := by
    refine (supports_map_smul (bdPerm bs) hu₀).mono ?_
    intro a ha
    rw [Finset.mem_coe, FinPerm.mem_map] at ha
    have := bdPerm_seen hpr hwD (hXD ha)
    rwa [FinPerm.apply_inv_self] at this
  have hρπsd : ∀ a ∈ sd, (bdPerm bs * π) a = a := fun a ha => by
    rw [FinPerm.mul_apply, hπ a (Finset.mem_union_left _ (Finset.mem_union_left _ (hsdG ha))),
      hρG a (hsdG ha)]
  set w : Y ⊕ A := (bdPerm bs * π) • z₁ with hw
  obtain ⟨κ, hκ, hκav⟩ :=
    exists_fresh_perm (supp (𝔸 := 𝔸) w \ D') D' (av ∪ D') Finset.sdiff_disjoint
  have hκsd : ∀ a ∈ sd, κ a = a := fun a ha => hκ a (hDD' (hsdD ha))
  have hgo : Tree.go c (κ • w) = bdPerm bs • u := by
    rw [← hgoEq κ (fun a ha => hκsd a ha) w, hw, ← hgoEq _ (fun a ha => hρπsd a ha) z₁, mul_smul,
      ← hu]
    exact hρu κ (fun a ha => hκ a ha)
  have hpoolEq : (bdPerm bs • x₁.pool).withTbl ((σ.dropOut s).dropTok s).toTbl =
      Cfg.one ((σ.dropOut s).dropTok s).toTbl s (Tree.go c (κ • w)) r (σ.tok.val s) := by
    rw [hpool, lk_one_eq, lk_smul_one, hρs, hρr, hρtk, hgo]
    rfl
  have hπr : π • r = r := smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_union_right _ ha)
  have hπz : π • z = z := smul_eq_of_fixes_supp fun a ha =>
    hπ a (Finset.mem_union_left _ (Finset.mem_union_right _ ha))
  have hκr : κ • r = r := smul_eq_of_fixes_supp fun a ha => hκ a (hDD' (hDr ha))
  have hκz : κ • z = z := smul_eq_of_fixes_supp fun a ha => hκ a (hDD' (hDz ha))
  have hDj : D' ⊆ D' ∪ (supp (𝔸 := 𝔸) (κ • w) \ D') := Finset.subset_union_left
  have hDD'' : D ⊆ D' ∪ (supp (𝔸 := 𝔸) (κ • w) \ D') := hDD'.trans hDj
  have hsout : s ∈ σ.out.dom := FMap.mem_dom_of_eq_some hout_s
  have hap := Finset.disjoint_left.1 hP.apart (Finset.mem_union_right _ hsout)
  simp only [Finset.mem_union, not_or] at hap
  obtain ⟨⟨hap1, hap2⟩, hap3⟩ := hap
  have hpv : x'.priv = o.priv := by
    rw [hBL.priv, henv]
    exact Finset.union_empty _
  refine ⟨κ • w, supp (𝔸 := 𝔸) (κ • w) \ D', ?_, ?_, hpoolEq, ?_, ?_, ?_, ?_⟩
  ·
    refine Finset.disjoint_left.2 fun a ha hav => ?_
    obtain ⟨ha1, ha2⟩ := Finset.mem_sdiff.1 ha
    rw [← Nom.map_supp, FinPerm.mem_map] at ha1
    by_cases hb : κ⁻¹ a ∈ D'
    · have e := hκ _ hb
      rw [FinPerm.apply_inv_self] at e
      rw [← e] at hb
      exact ha2 hb
    · refine Finset.disjoint_left.1 hκav ?_ hav
      rw [FinPerm.mem_map]
      exact Finset.mem_sdiff.2 ⟨ha1, hb⟩
  ·
    rw [lk_sumMap_smul H.hτs hκsd, hw, lk_sumMap_smul H.hτs hρπsd, hτz, mul_smul, hπz, hρz, hκz]
  ·
    refine ⟨hGD.trans hDD'', ⟨hK'.env.mono hDj, hDD'' hsD,
      (Cfg.supports_tbl hDσ).mono (Finset.coe_subset.2 hDD''), hDr.trans hDD'',
      fun Q hQ => (Cfg.supports_tok hDσ hQ).2.trans hDD'',
      hK'.state.mono (Finset.coe_subset.2 hDj)⟩, lk_stop _, ?_, hLib, ?_, ?_, ?_, ?_⟩
    · have h := hfit'
      rw [hpoolEq] at h
      exact fits_one_iff.1 h
    ·
      have hsσ : s ∉ σ.pool.dom := fun h => Finset.disjoint_left.1 hP.outThr hsout h
      simp only [Finset.mem_union, not_or]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [FMap.not_mem_dom_iff, hBL.pool s, henv, FMap.val_eq_none hap1]
        show ((σ.pool.val s).map fun e => (Tree.bind e.1 (Tree.go c'), e.2)) = none
        rw [FMap.val_eq_none hsσ]
        rfl
      · rw [hBL.out, henv]
        exact hap2
      · rw [hpv]
        exact hap3
    ·
      obtain ⟨sL, hsp, hse, hsf⟩ := hLib.conf
      have hGs : G ⊆ sL ∪ G := Finset.subset_union_right
      have hpr : Supports (↑(sL ∪ G) : Set 𝔸) x'.prod :=
        Cfg.supports_prod (hsp.mono (Finset.coe_subset.2 Finset.subset_union_left))
          (supports_iff_supp.2 (hBH.named.supp_part hGs
            (hse.mono (Finset.coe_subset.2 Finset.subset_union_left)))) hLib.prod
      show Disjoint (tkn (stripTok x'.priv x'.prod)) x'.free
      refine Finset.disjoint_of_subset_left ((lk_tkn_strip _ _).1.trans
        ((tkn_subset_supp _).trans (supp_subset hpr))) ?_
      exact Finset.disjoint_union_left.2 ⟨hsf, hLib.gFree⟩
    ·
      intro zz hzz
      have hz0 : Disjoint (tkn z₀) o.priv := hP.oldTok z₀ hF
      have hslot : ∀ i ∈ σ.slots, Disjoint (tkn (σ.part g i)) o.priv := fun i hi => by
        obtain ⟨q, -, hj⟩ := hF.prod.take hi
        exact hz0.mono_left (tkn_subset_of_join hj)
      refine lk_tkn_bigJoin hzz.prod fun i hi => ?_
      cases i with
      | thr t =>
        have ht : t ∈ ({s} : Finset 𝔸) := Cfg.thr_mem_slots.1 hi
        rw [Finset.mem_singleton] at ht
        rw [ht]
        have e : (Cfg.one ((σ.dropOut s).dropTok s).toTbl s (⊥ : Tree (thrSigF 𝔸 Fml S).R Y) r
            (σ.tok.val s)).part ((Env.liberal M sem E F).part x') (.thr s) = r := by
          simp [Cfg.part, Cfg.one]
        have er : σ.part g (.out s) = r := by simp [Cfg.part, hout_s]
        rw [e, hpv, ← er]
        exact hslot (.out s) (Cfg.out_mem_slots.2 hsout)
      | tok t =>
        rw [hpv]
        show Disjoint (tkn (optTok W t ((tokOne s (σ.tok.val s)).val t))) o.priv
        by_cases hts : t = s
        · rw [hts, tokOne_val_self]
          cases hq : σ.tok.val s with
          | none =>
            rw [optTok_none, tkn_emp]
            exact Finset.disjoint_empty_left _
          | some Q =>
            rw [optTok_some]
            exact Finset.disjoint_of_subset_left (tkn_runTok s Q)
              (Finset.disjoint_singleton_left.2 hap3)
        · rw [tokOne_val_of_ne hts, optTok_none, tkn_emp]
          exact Finset.disjoint_empty_left _
      | lock ℓ =>
        have hl := Cfg.lock_mem_slots.1 hi
        have e1 : (Cfg.one ((σ.dropOut s).dropTok s).toTbl s (⊥ : Tree (thrSigF 𝔸 Fml S).R Y) r
            (σ.tok.val s)).lk = σ.lk := rfl
        rw [e1] at hl
        have e : (Cfg.one ((σ.dropOut s).dropTok s).toTbl s (⊥ : Tree (thrSigF 𝔸 Fml S).R Y) r
            (σ.tok.val s)).part ((Env.liberal M sem E F).part x') (.lock ℓ) = σ.part g (.lock ℓ) :=
          rfl
        rw [e, hpv]
        exact hslot (.lock ℓ) (Cfg.lock_mem_slots.2 hl)
      | ent a =>
        have hl := Cfg.ent_mem_slots.1 hi
        have e1 : (Cfg.one ((σ.dropOut s).dropTok s).toTbl s (⊥ : Tree (thrSigF 𝔸 Fml S).R Y) r
            (σ.tok.val s)).th = σ.th := rfl
        rw [e1] at hl
        have e : (Cfg.one ((σ.dropOut s).dropTok s).toTbl s (⊥ : Tree (thrSigF 𝔸 Fml S).R Y) r
            (σ.tok.val s)).part ((Env.liberal M sem E F).part x') (.ent a) = σ.part g (.ent a) :=
          rfl
        rw [e, hpv]
        exact hslot (.ent a) (Cfg.ent_mem_slots.2 hl)
      | out t =>
        exact absurd (Cfg.out_mem_slots.1 hi) (Finset.notMem_empty t)
      | rest =>
        show Disjoint (tkn emp) x'.priv
        rw [tkn_emp]
        exact Finset.disjoint_empty_left _
      | env => exact (lk_tkn_strip x'.priv x'.prod).2
    ·
      rw [hfree, henv]
      refine Finset.union_subset (hoD.trans hDD'') ?_
      exact Finset.sdiff_subset.trans (Finset.subset_union_right.trans hDj)
  ·
    have h := hmemψ (κ * (bdPerm bs * π))
      (fun a ha => by rw [FinPerm.mul_apply, hρπsd a ha, hκsd a ha])
      (by rw [mul_smul, mul_smul, hπr, hρr, hκr]) _ hDD''
    rwa [mul_smul, ← hw] at h
  ·
    refine Tree.supports_ret_iff.2 (supports_iff_supp.2 fun a ha => ?_)
    by_cases h : a ∈ D'
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨ha, h⟩)
  ·
    obtain ⟨sc, hscσ, hscf⟩ := hP.conf
    refine ⟨sc ∩ D, (hone sc hscσ).inter (hone D hDσ), ?_⟩
    rw [hfree, henv]
    refine Finset.disjoint_union_right.2 ⟨hscf.mono_left Finset.inter_subset_left, ?_⟩
    refine Finset.disjoint_left.2 fun a ha ha' => ?_
    exact (Finset.mem_sdiff.1 ha').2 (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_inter.1 ha).2))

end

end SSA.V76b54c82.SC.Pool
