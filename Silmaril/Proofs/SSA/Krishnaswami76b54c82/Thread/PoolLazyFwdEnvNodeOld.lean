module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvCut.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeOld.Defs
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrOutVA.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvNodeOld
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LbThr LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt bdPerm)
open _root_.SSA.V79f482db.SC.Pool (CopyKept)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_fonCopyKeptL_of {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Zr : Type u}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Zr]
    {Q : Type u} [MulAction (FinPerm 𝔸) Q] {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {x : LzSt 𝔸 S W Fml Y Q} {σr σr' : Cfg 𝔸 S W Fml Zr}
    (h : CopyKept θ pre x σr σr') (hfix : ∀ a ∈ x.priv, bdPerm pre a = a) :
    FonCopyKeptL θ pre x σr σr' := by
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

theorem FonCopyKeptL.proof_carry {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Zr : Type u}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Zr]
    {Q : Type u} [MulAction (FinPerm 𝔸) Q] {θ : FinPerm 𝔸}
    {pre pre' : List (𝔸 × 𝔸)} {x y : LzSt 𝔸 S W Fml Y Q} {σr σr' : Cfg 𝔸 S W Fml Zr}
    (h : FonCopyKeptL θ pre x σr σr') (hp : bdPerm pre' • y.pool = bdPerm pre • x.pool)
    (hv : y.priv = x.priv) : FonCopyKeptL θ pre' y σr σr' := by
  intro ℓ R p hℓ hn
  rw [hp] at hℓ
  rw [hv] at hn
  exact h ℓ R p hℓ hn

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]

theorem proof_fon_lbThr_B {o o' : LibSt 𝔸 S W Fml Y E.Q} {B N : Finset 𝔸} {lab : SSA.Pool.Lbl 𝔸 W Fml}
    (h : LbThr M sem E o B N (.node lab) o') : B = ∅ := by
  cases h with
  | @out σ₂ σ₂' g₁ g₁' q s B₀ N V P l hbs hmade _ _ =>
    have hB₀ : B₀ = ∅ := by
      cases hbs with
      | fork => delta MvLbl.made at hmade; simp [Lbl.made] at hmade
      | stop => rfl
      | stopRest => rfl
      | node _ hn _ =>
        cases hn with
        | newlock => delta MvLbl.made at hmade; simp [Lbl.made] at hmade
        | _ => rfl
    rw [hB₀, Finset.empty_sdiff]

theorem proof_fon_after_of {P : SSA.Pool.Lbl 𝔸 W Fml → Prop} {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (hBd : FwdBindOk M sem E own G Rs F τz d Jr)
    (hFlush : FwdFlushOk M sem E own G Rs F τz d Jr)
    (hNB : FonNBAt P M sem E own G Rs F τz d Jr) :
    FeoAfterAt (fun l₀ => ∃ lab, l₀ = .node lab ∧ P lab) M sem E own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' q q' B N lb l₀ z l acc hPl hat hfit hrel hm hq hlb hacc hMv hF hB
    hck hgv _hJ _ho _hp _ho' hne hfr
  obtain ⟨lab, rfl, hPlab⟩ := hPl
  cases hrel with
  | node _ =>
  obtain ⟨Dl, σl, ql⟩ := l
  have hql : ql = Sum.inl x := hat.st
  subst hql
  have hB0 : B = ∅ := proof_fon_lbThr_B hlb
  subst hB0

  have hI := (hat.phase.resolve_left fun h => hne h.1).2.2
  have hfixP : ∀ a ∈ x.priv, bdPerm pre a = a := fun a ha =>
    hat.proph.fix (hI.seenPriv ha) (Finset.disjoint_left.1 hI.privWait ha)
  have hckL : FonCopyKeptL θ pre x σr σr' := proof_fonCopyKeptL_of hck hfixP
  set lbl : MvLbl 𝔸 W Fml Z := θ • (MvLbl.node lab : MvLbl 𝔸 W Fml Z) with hlbl
  obtain ⟨⟨hgD, hnw⟩, -⟩ := hNB H θ pre gh x D σr σr' q q' ∅ N lab z Dl σl acc hPlab
    hat.toFwdAtW hfit hm hq hlb hacc hMv hF hB hckL hgv hne hfr

  obtain ⟨y, pre', hyx, hpre', hsh, hpv, -, hpp, -, haty⟩ :=
    hBd H θ pre gh x (D, σr, q) Dl σl lbl hat.toFwdAtW hgD hnw
  have hyenv : y.env = x.env := haty.env.trans hat.env.symm
  obtain ⟨-, hy⟩ := hNB H θ pre' gh y D σr σr' q q' ∅ N lab z Dl σl acc hPlab haty hfit hm hq
    hlb hacc hMv hF hB (FonCopyKeptL.proof_carry hckL hpp hpv) (by rw [hyenv]; exact hgv) hne hfr
  obtain ⟨x₁, σl', zl, hFl, hrm, hMl, hFl', hat₁⟩ := hy fun b hb => (hpre' b hb).2
  have hρ' : (q'.1).pool ≠ FMap.empty := by rw [hq]; exact hne
  refine fwdMoveTo_of_W hFlush H ?_
  rcases hyx with rfl | hbd
  ·
    have hmove : (sys M sem (Env.lazyOf M sem E G Rs F)).move (Dl, σl, Sum.inl y) acc
        (Dl ∪ N.map θ.toEmbedding ∪ supp (𝔸 := 𝔸) zl.1, σl', Sum.inl x₁) :=
      EMove.mk hFl hrm hMl hFl' (Finset.disjoint_empty_left _)
    exact ⟨θ, pre', gh, x₁, _, _, hmove, Relation.ReflTransGen.refl, fun _ _ _ => rfl, hat₁, PreLink.of_mem fun b hb => (hpre' b hb).1⟩
  ·
    have hgv' : lbl.given.Nonempty := LzBd.fov_given hbd
    have hnc : ∀ t (xz : Z) p o, lbl ≠ .cont t xz p o := by
      intro t xz p o h
      rw [hlbl] at h
      cases h
    obtain ⟨zx, hFx⟩ := hat.fitL
    obtain ⟨gm, hMm, hgm2, hok, hFm⟩ := fov_take hgv' hnc hMl hsh.symm hFx
    obtain ⟨zm, hFzm⟩ := hFm
    have hzl : supp (𝔸 := 𝔸) zl.1 ⊆ Dl := Known.supp_whole haty.knownL hFl
    have hmv1 : (sys M sem (Env.lazyOf M sem E G Rs F)).move (Dl, σl, Sum.inl x) acc
        (Dl ∪ N.map θ.toEmbedding ∪ supp (𝔸 := 𝔸) zx.1, σl', Sum.inr (x₁, gm)) :=
      EMove.mk hFx ⟨y, hbd, hrm, hok⟩ hMm ⟨zm, hFzm⟩ (Finset.disjoint_empty_left _)
    have hmv2 : (sys M sem (Env.lazyOf M sem E G Rs F)).move
        (Dl ∪ N.map θ.toEmbedding ∪ supp (𝔸 := 𝔸) zx.1, σl', Sum.inr (x₁, gm)) false
        (Dl ∪ N.map θ.toEmbedding ∪ supp (𝔸 := 𝔸) zx.1 ∪ ∅ ∪ supp (𝔸 := 𝔸) zm.1, σl',
          Sum.inl x₁) :=
      EMove.mk hFzm ⟨rfl, rfl, rfl, rfl, rfl⟩ (Move.quiet hgm2.symm) hFl'
        (Finset.disjoint_empty_left _)
    have hsub : Dl ∪ N.map θ.toEmbedding ∪ supp (𝔸 := 𝔸) zl.1 ⊆
        Dl ∪ N.map θ.toEmbedding ∪ supp (𝔸 := 𝔸) zx.1 ∪ ∅ ∪ supp (𝔸 := 𝔸) zm.1 := by
      have h1 : Dl ∪ N.map θ.toEmbedding ⊆
          Dl ∪ N.map θ.toEmbedding ∪ supp (𝔸 := 𝔸) zx.1 ∪ ∅ ∪ supp (𝔸 := 𝔸) zm.1 :=
        Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
      exact Finset.union_subset h1 (hzl.trans (Finset.subset_union_left.trans h1))
    exact ⟨θ, pre', gh, x₁, _, _, hmv1, Relation.ReflTransGen.single hmv2,
      fun _ _ _ => rfl, hat₁.mono_names hsub hρ', PreLink.of_mem fun b hb => (hpre' b hb).1⟩

end

end SSA.V76b54c82.SC.Pool
