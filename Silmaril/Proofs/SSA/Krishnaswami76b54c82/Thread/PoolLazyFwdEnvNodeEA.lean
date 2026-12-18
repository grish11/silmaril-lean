module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeE.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeEA.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvNodeEA
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.Named.liberal Env.liberal LibSt LibSt.supports_iff)
open _root_.SSA.V15c66f83.SC.Pool (RoundPool.out_empty supports_noFree)
open _root_.SSA.V292a0645.SC.Pool (supports_lzOf)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt LzSt.seen_subset LzSt.supports_iff)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn LzSt.noFree RoundPool)
open _root_.SSA.Ve2a996fe.SC.Pool (BackInv Env.lazyOf Env.rest)
open _root_.SSA.Vf0941925.SC.Pool (fee_bsEnv_tight)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_fen_new_made {𝔸 : Type u} [DecidableEq 𝔸] {W : Type u} {Fml : Type u}
    (l : SSA.Pool.Lbl 𝔸 W Fml) : l.new ⊆ l.made := by
  cases l <;> first | exact Finset.Subset.refl _ | exact Finset.empty_subset _

theorem proof_fen_bsEnv_made {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    {X : Type u} [Nominal 𝔸 X] {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]
    {G : Finset 𝔸} (hN : E.Named G) {x x' : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q}
    {B N : Finset 𝔸} {l : SSA.Pool.Lbl 𝔸 W Fml} {acc : Bool} (h : BsEnv sem E x B N (.node l) acc x') :
    l.made ⊆ B := by
  cases h with
  | env hmE _ _ _ => exact hN.fresh _ _ _ _ _ _ hmE

theorem proof_fen_given_smul {X : Type u} [Nominal 𝔸 X] (π : FinPerm 𝔸) (l : SSA.Pool.Lbl 𝔸 W Fml) :
    (π • (MvLbl.node l : MvLbl 𝔸 W Fml X)).given =
      (MvLbl.node l : MvLbl 𝔸 W Fml X).given.map π.toEmbedding := by
  cases l <;> (delta MvLbl.given; delta Lbl.given; simp [map_supp])

theorem RoundPool.proof_withTbl {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Z : Type u} {Zr : Type u}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Z] [Nominal 𝔸 Zr]
    {τz : Zr → Z} {σr : Cfg 𝔸 S W Fml Zr} {σ : Cfg 𝔸 S W Fml Z}
    (h : RoundPool τz σr σ) (T T' : Tbl 𝔸 W Fml) : RoundPool τz (σr.withTbl T) (σ.withTbl T') :=
  ⟨h.pool, h.out, h.tok, h.rest⟩

theorem proof_feeNodeNBOk_of (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop)
    (hL : FeeNodeLblOk M sem E own G Rs F τz d Jr) :
    FeeNodeNBOk M sem E own G Rs F τz d Jr := by
  intro H θ θ' pre gh x D σr σr' q q' B N lab z Dl σl acc hat hfit hm hq hbs hfree hpriv hMv hF hB
    hck hgv hne hag hNV
  obtain ⟨hlab1, hlab2⟩ := hL H θ θ' pre gh x D σr σr' q q' B N lab z Dl σl acc hat hfit hm hq hbs
    hfree hpriv hMv hF hB hck hgv hne hag hNV
  refine ⟨hlab1, fun hpb => ?_⟩
  obtain ⟨p', Tl', hprodL, hMl, hFl', htbl, hT⟩ := hlab2 hpb
  have hW := H.back.w1
  have hsem := H.back.semEq
  have hNE := H.back.named
  have libN : (Env.liberal M sem E F).Named G :=
    Env.Named.liberal hW H.back.pers H.back.equiv H.back.noInv hsem hNE H.fEq

  have hsys : (sys M sem (Env.goOn M sem E F d)).move (D, σr, q) acc
      (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') :=
    EMove.mk hfit (Or.inr ⟨.node lab, LRel.node lab, hm⟩) hMv hF hB
  have hK' := Known.move hat.knownR hsys
  have hNB : N = B := fee_bsEnv_tight H.tight hbs
  subst hNB
  obtain ⟨ρ, g, o⟩ := q
  obtain ⟨ρ', g', o'⟩ := q'
  simp only at hq
  subst ρ'
  simp only at hbs hfree hpriv hMv hF hne hfit hK' hprodL htbl hT
  have hro := hat.restOut
  simp only at hro
  have hm0 := hm
  cases hm with
  | env hlibmv _ hok hprod =>

  rcases hat.phase with ⟨hp0, -⟩ | ⟨-, hσo, hI⟩
  · exact absurd hp0 hne

  cases hMv with
  | node hEA hnewR =>
  rename_i T'

  obtain ⟨s, hsD, hsσ, hsq, hsθ⟩ := hat.names
  have hso : Supports (↑s : Set 𝔸) o :=
    fun π hπ => congrArg (fun q : (Env.goOn M sem E F d).Q => q.2.2) (hsq π hπ)
  have hsρ : Supports (↑s : Set 𝔸) ρ :=
    fun π hπ => congrArg (fun q : (Env.goOn M sem E F d).Q => q.1) (hsq π hπ)
  have hGD : G ⊆ D := hat.gKnown
  have hxS : Supports (↑Dl : Set 𝔸) x := supports_lzOf
    (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) hat.knownL.state
  have hGDl : G ⊆ Dl := hI.seenG.trans (LzSt.seen_subset (supports_noFree hxS))
  obtain ⟨zl, hzl⟩ := hat.fitL
  have hsA : ∀ a ∈ s, θ' a = θ a := fun a ha => hag a (hsD ha) (hsθ a ha)
  have hθ'G : ∀ a ∈ G, θ' a = a := fun a ha =>
    (hag a (hGD ha) (by rw [hat.fixG a ha]; exact hGDl ha)).trans (hat.fixG a ha)
  have hθ's : ∀ a ∈ (↑s : Set 𝔸), θ' a = θ a := fun a ha => hsA a ha
  have hθ'σ : θ' • σr = θ • σr := hsσ.smul_eq_of_eqOn hθ's
  have hθ'ρ : θ' • ρ = θ • ρ := hsρ.smul_eq_of_eqOn hθ's
  have hxo : θ' • o = x.env := (hso.smul_eq_of_eqOn hθ's).trans hat.env.symm
  set N' : Finset 𝔸 := N.map θ'.toEmbedding with hN'
  have hpart : ∀ q : (Env.liberal M sem E F).Q,
      (Env.liberal M sem E F).part (θ' • q) = θ' • (Env.liberal M sem E F).part q :=
    libN.part θ' hθ'G

  have hbs' : BsEnv sem E (x.env.pool, x.env.prod, x.env.env) N' N'
      (θ' • (MvLbl.node lab : MvLbl 𝔸 W Fml Y)) acc
      ((θ' • o').pool, (θ' • o').prod, (θ' • o').env) := by
    have h := hbs.smul hsem hNE hθ'G
    rw [← hxo]; exact h
  have hfr : (θ' • o').free = x.env.free := by
    rw [← hxo]
    show o'.free.map θ'.toEmbedding = o.free.map θ'.toEmbedding
    rw [hfree]
  have hpv : (θ' • o').priv = x.env.priv := by
    rw [← hxo]
    show o'.priv.map θ'.toEmbedding = o.priv.map θ'.toEmbedding
    rw [hpriv]
  have hok' : MvOk sem ((Env.liberal M sem E F).part x.env) (θ' • (MvLbl.node lab : MvLbl 𝔸 W Fml Y))
      ((Env.liberal M sem E F).part (θ' • o')) := by
    rw [← hxo, hpart, hpart]
    exact hok.smul hsem θ'

  obtain ⟨s0, hGs0, hs0x, hs0seen, hs0w⟩ := hI.libFix
  have hs0t : Supports (↑s0 : Set 𝔸) (x.env.pool, x.env.prod, x.env.env) := by
    obtain ⟨e1, e2, e3, -, -⟩ := LibSt.supports_iff.1 hs0x
    exact supports_pair e1 (supports_pair e2 e3)
  obtain ⟨-, hlS⟩ := hbs'.made hNE hGs0 hs0t
  have hlnY : (θ' • (MvLbl.node lab : MvLbl 𝔸 W Fml Y)).names ⊆
      s0 ∪ N' ∪ (θ' • (MvLbl.node lab : MvLbl 𝔸 W Fml Y)).given := MvLbl.supports_iff.1 hlS
  have hnames_eq : (θ' • (MvLbl.node lab : MvLbl 𝔸 W Fml Z)).names =
      (θ' • (MvLbl.node lab : MvLbl 𝔸 W Fml Y)).names := by
    simp only [MvLbl.smul_node, MvLbl.names]
  have hgiven_eq : (θ' • (MvLbl.node lab : MvLbl 𝔸 W Fml Z)).given =
      (θ' • (MvLbl.node lab : MvLbl 𝔸 W Fml Y)).given := by
    delta MvLbl.given; simp only [MvLbl.smul_node]
  set lbl : MvLbl 𝔸 W Fml Z := θ' • (MvLbl.node lab : MvLbl 𝔸 W Fml Z) with hlbl
  set l₀ : MvLbl 𝔸 W Fml Y := θ' • (MvLbl.node lab : MvLbl 𝔸 W Fml Y) with hl₀
  have hll : LRel NoRes lbl l₀ := LRel.node (θ' • lab)

  set x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) :=
    ⟨x.pool, p', θ' • o', x.wait, x.priv, x.bound, x.seen ∪ N' ∪ lbl.names, x.park⟩ with hx₁

  have hxpS : Supports (↑Dl : Set 𝔸) x.pool := (LzSt.supports_iff.1 hxS).1
  have hpdom : x.pool.pool.dom ⊆ Dl :=
    FMap.dom_subset_of_supports (Cfg.supports_iff.1 hxpS).2.1
  have hodom : x.pool.out.dom ⊆ Dl :=
    FMap.dom_subset_of_supports (Cfg.supports_iff.1 hxpS).2.2.1
  have hmadeN : (θ' • lab).made ⊆ N' := proof_fen_bsEnv_made hNE hbs'
  have hNDl : Disjoint N' Dl :=
    hNV.mono_right (Finset.subset_union_left.trans
      (Finset.subset_union_left.trans Finset.subset_union_left))
  have hnewL : ∀ l', l₀ = .node l' → Disjoint l'.new (x.pool.pool.dom ∪ x.pool.out.dom) := by
    intro l' hl'
    have e : l' = θ' • lab := (MvLbl.node.inj hl').symm
    subst e
    exact ((Finset.disjoint_union_right.2 ⟨hNDl.mono_right hpdom, hNDl.mono_right hodom⟩).mono_left
      ((proof_fen_new_made _).trans hmadeN))

  have hlw : Disjoint lbl.names x.wait := hlab1.2
  have hrm : (Env.rest M sem (Env.liberal M sem E F) G (fun q : LibSt 𝔸 S W Fml Y E.Q => q.free) Rs
      fun x => F x.env).move x N' N' lbl acc x₁ := by
    refine ⟨Or.inr (Or.inr ⟨l₀, hll, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩), hlw, hlw,
      Finset.subset_union_right.trans Finset.subset_union_left, hT.stop⟩
    exact BsEnv.env (Or.inr ⟨hbs', hfr, hpv⟩) hnewL hok' hprodL
  have hzlD : supp (𝔸 := 𝔸) zl.1 ⊆ Dl := Known.supp_whole hat.knownL hzl
  have hd : Disjoint N' (Dl ∪ supp (𝔸 := 𝔸) zl.1) :=
    hNDl.mono_right (Finset.union_subset Finset.Subset.rfl hzlD)
  have hmove : (sys M sem (Env.lazyOf M sem E G Rs F)).move (Dl, σl, Sum.inl x) acc
      (Dl ∪ N' ∪ supp (𝔸 := 𝔸) zl.1, σl.withTbl Tl', Sum.inl x₁) :=
    EMove.mk hzl hrm hMl hFl' hd

  have hDσ : Supports (↑Dl : Set 𝔸) σl := hat.knownL.pool
  have hDx : Supports (↑Dl : Set 𝔸) (LzSt.noFree x) := supports_noFree hxS
  have hσlo : σl.out = FMap.empty := (RoundPool.out_empty hat.round) hσo
  have hI' : BackInv (Q := E.Q) sem own G gh (Dl ∪ N' ∪ supp (𝔸 := 𝔸) zl.1) (σl.withTbl Tl')
      (SSA.Vc314fd3e.SC.Pool.LzSt.noFree x₁) ((Env.liberal M sem E F).part x₁.env) (E.part x₁.env.env) :=
    backInv_env_E (F := F) (y := (LzSt.noFree x)) (x₁ := (SSA.Vc314fd3e.SC.Pool.LzSt.noFree x₁)) H.back (l := lbl)
      hll hbs' ⟨rfl, hpv⟩ hnewL hok' hprodL
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hI hDσ hDx hzl hlw hlw hMl hd hσlo hσlo rfl rfl

  have hgs : lab.given ⊆ s := by
    cases hEA with
    | fork _ _ _ _ => exact Finset.empty_subset _
    | stop _ _ _ _ _ _ => exact Finset.empty_subset _
    | gone _ _ _ _ _ _ => exact Finset.empty_subset _
    | node _ hact => exact hact.given_subset (Cfg.supports_tbl hsσ)
  have hqs : Supports (↑(s ∪ G) : Set 𝔸) ((ρ, g, o) : (Env.goOn M sem E F d).Q) :=
    hsq.mono (Finset.coe_subset.2 Finset.subset_union_left)
  obtain ⟨hq'S, hlabS⟩ := BsEnv.made libN Finset.subset_union_right hqs hm0
  have hsub3 : s ∪ G ∪ N ∪ (MvLbl.node lab : MvLbl 𝔸 W Fml Y).given ⊆ s ∪ G ∪ N := by
    intro a ha
    simp only [Finset.mem_union] at ha ⊢
    rcases ha with ((ha | ha) | ha) | ha
    · exact Or.inl (Or.inl ha)
    · exact Or.inl (Or.inr ha)
    · exact Or.inr ha
    · exact Or.inl (Or.inl (hgs ha))
  have hstS : Supports (↑(s ∪ G ∪ N) : Set 𝔸) ((ρ, g', o') : (Env.goOn M sem E F d).Q) :=
    hq'S.mono (Finset.coe_subset.2 hsub3)
  have hlabN : lab.names ⊆ s ∪ G ∪ N :=
    (MvLbl.supports_iff.1 (hlabS.mono (Finset.coe_subset.2 hsub3)) : _)
  have hsσ' : Supports (↑(s ∪ G ∪ N) : Set 𝔸) σr :=
    hsσ.mono (Finset.coe_subset.2 (Finset.subset_union_left.trans Finset.subset_union_left))
  have hσ'S : Supports (↑(s ∪ G ∪ N) : Set 𝔸) (σr.withTbl T') := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := Cfg.supports_iff.1 hsσ'
    exact Cfg.supports_iff.2 ⟨hEA.supports_tbl h1 hlabN, h2, h3, h4, h5⟩
  have hs'D : s ∪ G ∪ N ⊆ D ∪ N ∪ supp (𝔸 := 𝔸) z.1 := by
    intro a ha
    simp only [Finset.mem_union] at ha ⊢
    rcases ha with (ha | ha) | ha
    · exact Or.inl (Or.inl (hsD ha))
    · exact Or.inl (Or.inl (hGD ha))
    · exact Or.inl (Or.inr ha)

  obtain ⟨s₁, hs₁p, hs₁e, hs₁f⟩ := hat.libFree
  have hGs₁ : G ⊆ s₁ ∪ G := Finset.subset_union_right
  have hpr : Supports (↑(s₁ ∪ G) : Set 𝔸) x.env.prod :=
    Cfg.supports_prod (hs₁p.mono (Finset.coe_subset.2 Finset.subset_union_left))
      (supports_iff_supp.2 (hNE.supp_part hGs₁
        (hs₁e.mono (Finset.coe_subset.2 Finset.subset_union_left)))) hI.libProd
  obtain ⟨h1, -⟩ := hbs'.made hNE hGs₁ (supports_pair
    (hs₁p.mono (Finset.coe_subset.2 Finset.subset_union_left))
    (supports_pair hpr (hs₁e.mono (Finset.coe_subset.2 Finset.subset_union_left))))
  have hgl₀ : l₀.given = (θ • (MvLbl.node lab : MvLbl 𝔸 W Fml Zr)).given := by
    rw [hl₀, proof_fen_given_smul, proof_fen_given_smul]
    show lab.given.map θ'.toEmbedding = lab.given.map θ.toEmbedding
    ext b
    simp only [Finset.mem_map, FinPerm.toEmbedding_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, (hsA a (hgs ha)).symm⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, hsA a (hgs ha)⟩
  have hX : Disjoint (s₁ ∪ G ∪ N' ∪ l₀.given) (θ' • o').free := by
    rw [hfr]
    refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_left.2 ⟨hs₁f, hat.gFree⟩, ?_⟩, by rw [hgl₀]; exact hgv⟩
    exact hNV.mono_right (Finset.subset_union_right.trans
      (Finset.subset_union_left.trans Finset.subset_union_left))
  have hfx : x₁.env.free = x.env.free := hfr

  refine ⟨x₁, σl.withTbl Tl', zl, hzl, hrm, hMl, hFl', ?_⟩
  exact
    { fixG := hθ'G
      names := ⟨s ∪ G ∪ N, hs'D, hσ'S, hstS, by
        intro a ha
        simp only [Finset.mem_union] at ha ⊢
        rcases ha with (ha | ha) | ha
        · exact Or.inl (Or.inl (by rw [hsA a ha]; exact hsθ a ha))
        · exact Or.inl (Or.inl (by rw [hθ'G a ha]; exact hGDl ha))
        · exact Or.inl (Or.inr (Finset.mem_map_of_mem _ ha))⟩
      restOut := hro
      gKnown := hGD.trans (Finset.subset_union_left.trans Finset.subset_union_left)
      st := rfl
      env := rfl
      round := by
        have h := (RoundPool.proof_withTbl hat.round) (θ' • T') Tl'
        rw [← hθ'σ] at h
        exact h
      proph := ⟨hat.proph.wait, fun b hb => by
          show b.2 ∉ x.seen ∪ N' ∪ lbl.names
          simp only [Finset.mem_union, not_or]
          have hbV : b.2 ∉ N' := fun hN => Finset.disjoint_left.1 hNV hN
            (Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_map_of_mem hb)))
          refine ⟨⟨hat.proph.seen b hb, hbV⟩, fun hn => ?_⟩
          rw [hnames_eq] at hn
          have hn' := hlnY hn
          simp only [Finset.mem_union] at hn'
          rcases hn' with (h0 | h0) | h0
          · exact hat.proph.seen b hb (hs0seen h0)
          · exact hbV h0
          · exact hpb b hb (by rw [hgiven_eq]; exact h0),
        hat.proph.nodup, hat.proph.apart, hat.proph.made⟩
      every := hat.every
      preFst := hat.preFst
      rest := by
        have h := hat.rest
        simp only at h ⊢
        rw [hθ'ρ]
        obtain ⟨r₀, ph, j1, j2, j3⟩ := h.rest
        refine ⟨h.pool, h.tok, h.out, r₀, ph, j1, ?_, j3⟩
        have hf : (x.pool.th.dom.filter fun a => a ∉ x.priv ∧ a ∉ (σl.withTbl Tl').th.dom) =
            x.pool.th.dom.filter fun a => a ∉ x.priv ∧ a ∉ σl.th.dom := by
          refine Finset.filter_congr fun a ha => ?_
          have := hat.thPriv ha
          simp [this]
        rw [hf]
        exact j2
      tbl := ⟨htbl.lk, htbl.th⟩
      restTbl := hat.restTbl
      prodR := hprod
      phase := Or.inr ⟨hne, hσo, hI'⟩
      libFree := ⟨s₁ ∪ G ∪ N' ∪ l₀.given,
        fun π hπ => congrArg Prod.fst (h1 π hπ),
        fun π hπ => congrArg (fun y => y.2.2) (h1 π hπ), hX⟩
      tkFree := by rw [hfx]; exact hT.tkFree
      gFree := by rw [hfx]; exact hat.gFree
      keyFree := by
        rw [hfx]
        have hk := hat.keyFree
        have hk2 := hT.keyTbl
        simp only [Finset.disjoint_union_left] at hk hk2 ⊢
        exact ⟨⟨⟨⟨⟨⟨hk.1.1.1.1.1.1, hk.1.1.1.1.1.2⟩, hk2.1⟩, hk2.2⟩, hk.1.1.2⟩, hk.1.2⟩, hk.2⟩
      slotFree := by rw [hfx]; exact hT.slotFree
      privTk := hT.privTk
      freeSeen := by
        rw [hfx]
        exact hat.freeSeen.trans (Finset.subset_union_left.trans Finset.subset_union_left)
      freeWait := by rw [hfx]; exact hat.freeWait
      pcFreeL := fun _ => by rw [hfx]; exact hat.pcFreeL hne
      slotPriv := hT.slotPriv
      privLk := hT.privLk
      privTh := hT.privTh
      cpHeld := hT.cpHeld
      thPriv := hat.thPriv
      cpShare := cpShare_env hat.cpShare
      loose := Loose.move hMl hzl hFl' hat.loose
      knownL := Known.move hat.knownL hmove
      knownR := hK'
      fitL := hFl'
      fitR := hF }

end

end SSA.V76b54c82.SC.Pool
