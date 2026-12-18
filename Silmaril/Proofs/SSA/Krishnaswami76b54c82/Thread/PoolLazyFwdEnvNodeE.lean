module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdBind.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvERest.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeE.Defs
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdFlush.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrOutVA.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvNodeE
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt bdPerm)
open _root_.SSA.V79f482db.SC.Pool (CopyKept)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)
open _root_.SSA.Vf0941925.SC.Pool (fee_bsEnv_tight)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_copyKeptL_of {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Zr : Type u}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Zr]
    {Q : Type u} [MulAction (FinPerm 𝔸) Q] {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {x : LzSt 𝔸 S W Fml Y Q} {σr σr' : Cfg 𝔸 S W Fml Zr}
    (h : CopyKept θ pre x σr σr') (hfix : ∀ a ∈ x.priv, bdPerm pre a = a) :
    CopyKeptL θ pre x σr σr' := by
  intro ℓ R p hℓ hp
  set π := bdPerm pre
  rw [Cfg.smul_toTbl] at hℓ
  have hv : (π • x.pool.lk).val ℓ = some (R, .free p) := hℓ
  rw [FMap.smul_val] at hv
  obtain ⟨e, he, he'⟩ := Option.map_eq_some_iff.1 hv
  have hn : π⁻¹ ℓ ∉ x.priv := fun hn => by
    have := hfix _ hn
    rw [FinPerm.apply_inv_self] at this
    exact hp (this ▸ hn)
  have hheld : ∀ e', x.pool.lk.val (π⁻¹ ℓ) = some e' → e'.2.isHeld = false := by
    intro e' he''
    rw [he] at he''
    cases he''
    have : (π • e).2.isHeld = false := by rw [he']; rfl
    rwa [show (π • e).2 = π • e.2 from rfl, LockE.smul_isHeld] at this
  have := h.1 (π⁻¹ ℓ) (Finset.mem_sdiff.2 ⟨FMap.mem_dom_of_eq_some he, hn⟩) hheld
  rwa [FinPerm.apply_inv_self] at this

theorem CopyKeptL.proof_carry {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Zr : Type u}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Zr]
    {Q : Type u} [MulAction (FinPerm 𝔸) Q] {θ : FinPerm 𝔸}
    {pre pre' : List (𝔸 × 𝔸)} {x y : LzSt 𝔸 S W Fml Y Q} {σr σr' : Cfg 𝔸 S W Fml Zr}
    (h : CopyKeptL θ pre x σr σr') (hp : bdPerm pre' • y.pool = bdPerm pre • x.pool)
    (hv : y.priv = x.priv) : CopyKeptL θ pre' y σr σr' := by
  intro ℓ R p hℓ hn
  rw [hp] at hℓ
  rw [hv] at hn
  exact h ℓ R p hℓ hn

theorem proof_feeAfterNodeOk_of (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop)
    (hNB : FeeNodeNBOk M sem E own G Rs F τz d Jr) :
    FeeAfterNodeOk M sem E own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' q q' B N lab z l acc hat hfit hm hq hbs hfree hpriv hMv hF hB hck
    hgv _hJ _ho _ho' hne
  obtain ⟨Dl, σl, ql⟩ := l
  have hql : ql = Sum.inl x := hat.st
  subst hql
  have hNB' : N = B := fee_bsEnv_tight H.tight hbs
  subst hNB'

  have hI := (hat.phase.resolve_left fun h => hne h.1).2.2
  have hfixP : ∀ a ∈ x.priv, bdPerm pre a = a := fun a ha =>
    hat.proph.fix (hI.seenPriv ha) (Finset.disjoint_left.1 hI.privWait ha)
  have hckL : CopyKeptL θ pre x σr σr' := proof_copyKeptL_of hck hfixP

  set V : Finset 𝔸 := Dl ∪ x.env.free ∪ x.wait ∪ (pre.map Prod.snd).toFinset with hV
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
  have hag : ∀ a ∈ D, θ a ∈ Dl → θ' a = θ a := fun a ha hθa =>
    hθ'A a (Finset.mem_filter.2 ⟨ha, hθa⟩)
  set lbl : MvLbl 𝔸 W Fml Z := θ' • (MvLbl.node lab : MvLbl 𝔸 W Fml Z) with hlbl
  obtain ⟨⟨hgD, hnw⟩, -⟩ := hNB H θ θ' pre gh x D σr σr' q q' N N lab z Dl σl acc hat.toFwdAtW
    hfit hm hq hbs hfree hpriv hMv hF hB hckL hgv hne hag hNV

  obtain ⟨y, pre', hyx, hpre', hsh, hpv, hwt, hpp, -, haty⟩ :=
    fwdBindOk E own G Rs F τz d Jr H θ pre gh x (D, σr, q) Dl σl lbl hat.toFwdAtW hgD hnw
  have hyenv : y.env = x.env := haty.env.trans hat.env.symm
  have hpsub : ((pre'.map Prod.snd).toFinset : Finset 𝔸) ⊆ (pre.map Prod.snd).toFinset := by
    intro a ha
    simp only [List.mem_toFinset, List.mem_map] at ha ⊢
    obtain ⟨b, hb, rfl⟩ := ha
    exact ⟨b, (hpre' b hb).1, rfl⟩
  have hNVy : Disjoint (N.map θ'.toEmbedding)
      (Dl ∪ y.env.free ∪ y.wait ∪ (pre'.map Prod.snd).toFinset) := by
    refine hNV.mono_right ?_
    rw [hyenv]
    exact Finset.union_subset_union (Finset.union_subset_union Finset.Subset.rfl hwt) hpsub
  obtain ⟨-, hy⟩ := hNB H θ θ' pre' gh y D σr σr' q q' N N lab z Dl σl acc haty hfit hm hq hbs
    hfree hpriv hMv hF hB (CopyKeptL.proof_carry hckL hpp hpv) (by rw [hyenv]; exact hgv) hne hag hNVy
  obtain ⟨x₁, σl', zl, hFl, hrm, hMl, hFl', hat₁⟩ := hy fun b hb => (hpre' b hb).2
  have hρ' : (q'.1).pool ≠ FMap.empty := by rw [hq]; exact hne
  have hzl : supp (𝔸 := 𝔸) zl.1 ⊆ Dl := by
    have hK := haty.knownL
    exact Known.supp_whole hK hFl
  have hd : Disjoint (N.map θ'.toEmbedding) (Dl ∪ supp (𝔸 := 𝔸) zl.1) :=
    hNV.mono_right (Finset.union_subset (Finset.subset_union_left.trans
      (Finset.subset_union_left.trans Finset.subset_union_left))
      (hzl.trans (Finset.subset_union_left.trans
        (Finset.subset_union_left.trans Finset.subset_union_left))))
  refine fwdMoveTo_of_W (fwdFlushOk E own G Rs F τz d Jr) H ?_
  rcases hyx with rfl | hbd
  ·
    have hmove : (sys M sem (Env.lazyOf M sem E G Rs F)).move (Dl, σl, Sum.inl y) acc
        (Dl ∪ N.map θ'.toEmbedding ∪ supp (𝔸 := 𝔸) zl.1, σl', Sum.inl x₁) :=
      EMove.mk hFl hrm hMl hFl' hd
    exact ⟨θ', pre', gh, x₁, _, _, hmove, Relation.ReflTransGen.refl,
      fun a ha hθa => hag a ha hθa, hat₁, PreLink.of_mem fun b hb => (hpre' b hb).1⟩
  ·
    have hgv' : lbl.given.Nonempty := LzBd.fov_given hbd
    have hnc : ∀ t (xz : Z) p o, lbl ≠ .cont t xz p o := by
      intro t xz p o h
      rw [hlbl] at h
      cases h
    obtain ⟨zx, hFx⟩ := hat.fitL
    obtain ⟨gm, hMm, hgm2, hok, hFm⟩ := fov_take hgv' hnc hMl hsh.symm hFx
    obtain ⟨zm, hFzm⟩ := hFm
    have hzx : supp (𝔸 := 𝔸) zx.1 ⊆ Dl := Known.supp_whole hat.knownL hFx
    have hdx : Disjoint (N.map θ'.toEmbedding) (Dl ∪ supp (𝔸 := 𝔸) zx.1) :=
      hNV.mono_right (Finset.union_subset (Finset.subset_union_left.trans
        (Finset.subset_union_left.trans Finset.subset_union_left))
        (hzx.trans (Finset.subset_union_left.trans
          (Finset.subset_union_left.trans Finset.subset_union_left))))
    have hmv1 : (sys M sem (Env.lazyOf M sem E G Rs F)).move (Dl, σl, Sum.inl x) acc
        (Dl ∪ N.map θ'.toEmbedding ∪ supp (𝔸 := 𝔸) zx.1, σl', Sum.inr (x₁, gm)) :=
      EMove.mk hFx ⟨y, hbd, hrm, hok⟩ hMm ⟨zm, hFzm⟩ hdx
    have hmv2 : (sys M sem (Env.lazyOf M sem E G Rs F)).move
        (Dl ∪ N.map θ'.toEmbedding ∪ supp (𝔸 := 𝔸) zx.1, σl', Sum.inr (x₁, gm)) false
        (Dl ∪ N.map θ'.toEmbedding ∪ supp (𝔸 := 𝔸) zx.1 ∪ ∅ ∪ supp (𝔸 := 𝔸) zm.1, σl',
          Sum.inl x₁) :=
      EMove.mk hFzm ⟨rfl, rfl, rfl, rfl, rfl⟩ (Move.quiet hgm2.symm) hFl'
        (Finset.disjoint_empty_left _)
    have hsub : Dl ∪ N.map θ'.toEmbedding ∪ supp (𝔸 := 𝔸) zl.1 ⊆
        Dl ∪ N.map θ'.toEmbedding ∪ supp (𝔸 := 𝔸) zx.1 ∪ ∅ ∪ supp (𝔸 := 𝔸) zm.1 := by
      have h1 : Dl ∪ N.map θ'.toEmbedding ⊆
          Dl ∪ N.map θ'.toEmbedding ∪ supp (𝔸 := 𝔸) zx.1 ∪ ∅ ∪ supp (𝔸 := 𝔸) zm.1 :=
        Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
      exact Finset.union_subset h1 (hzl.trans (Finset.subset_union_left.trans h1))
    exact ⟨θ', pre', gh, x₁, _, _, hmv1, Relation.ReflTransGen.single hmv2,
      fun a ha hθa => hag a ha hθa, hat₁.mono_names hsub hρ', PreLink.of_mem fun b hb => (hpre' b hb).1⟩

end

end SSA.V76b54c82.SC.Pool
