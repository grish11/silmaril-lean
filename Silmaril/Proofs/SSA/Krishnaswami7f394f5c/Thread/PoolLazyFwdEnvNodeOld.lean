module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeOld.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdEnvCut.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdEnvNodeOld.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdThrOutVA.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvNodeOld
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.V2a3fbcd1.SC.Pool (bdPerm)
open _root_.SSA.V76b54c82.SC.Pool (FonCopyKeptL PreLink.of_mem fonCopyKeptL_of fon_lbThr_B fov_take)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]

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
  have hB0 : B = ∅ := fon_lbThr_B hlb
  subst hB0

  have hI := (hat.phase.resolve_left fun h => hne h.1).2.2
  have hfixP : ∀ a ∈ x.priv, bdPerm pre a = a := fun a ha =>
    hat.proph.fix (hI.seenPriv ha) (Finset.disjoint_left.1 hI.privWait ha)
  have hckL : FonCopyKeptL θ pre x σr σr' := fonCopyKeptL_of hck hfixP
  set lbl : MvLbl 𝔸 W Fml Z := θ • (MvLbl.node lab : MvLbl 𝔸 W Fml Z) with hlbl
  obtain ⟨⟨hgD, hnw⟩, -⟩ := hNB H θ pre gh x D σr σr' q q' ∅ N lab z Dl σl acc hPlab
    hat.toFwdAtW hfit hm hq hlb hacc hMv hF hB hckL hgv hne hfr

  obtain ⟨y, pre', hyx, hpre', hsh, hpv, -, hpp, -, haty⟩ :=
    hBd H θ pre gh x (D, σr, q) Dl σl lbl hat.toFwdAtW hgD hnw
  have hyenv : y.env = x.env := haty.env.trans hat.env.symm
  obtain ⟨-, hy⟩ := hNB H θ pre' gh y D σr σr' q q' ∅ N lab z Dl σl acc hPlab haty hfit hm hq
    hlb hacc hMv hF hB (hckL.carry hpp hpv) (by rw [hyenv]; exact hgv) hne hfr
  obtain ⟨x₁, σl', zl, hFl, hrm, hMl, hFl', hat₁, hp1, hv1, hk1, hsn1, hfr1⟩ :=
    hy fun b hb => (hpre' b hb).2
  have hlands := lands_frame haty hat₁ hMl (by rw [hp1]) (by rw [hp1]) hv1 hk1
  have hrec : MvRec M sem E F d θ pre x θ pre' x₁ (q.1.pool = FMap.empty) D Dl q q' ∅ N
      (.node lab) acc True := by
    have e1 : bdPerm pre' • x₁.pool = bdPerm pre • x.pool := by rw [hp1, hpp]
    refine MvRec.of_own (PreLink.of_mem fun b hb => (hpre' b hb).1) (by rw [hv1, hpv])
      (fun a ha => Or.inl (by rw [hq] at ha; exact ha)) (fun m e h => ?_) (fun m e h => ?_)
    · rw [← e1]; exact h
    · rw [← e1]; exact h
  have hρ' : (q'.1).pool ≠ FMap.empty := by rw [hq]; exact hne
  refine fwdMoveTo_of_W hFlush H ?_
  rcases hyx with rfl | hbd
  ·
    have hmove : (sys M sem (Env.lazyOf M sem E G Rs F)).move (Dl, σl, Sum.inl y) acc
        (Dl ∪ N.map θ.toEmbedding ∪ supp (𝔸 := 𝔸) zl.1, σl', Sum.inl x₁) :=
      EMove.mk hFl hrm hMl hFl' (Finset.disjoint_empty_left _)
    exact ⟨θ, pre', gh, x₁, _, _, hmove, LzStepTo.mk' hMl hsn1 hfr1 hlands,
      Relation.ReflTransGen.refl, fun _ _ _ => rfl, hat₁, hrec⟩
  ·
    have hgv' : lbl.given.Nonempty := SSA.V76b54c82.SC.Pool.LzBd.fov_given hbd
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
    exact ⟨θ, pre', gh, x₁, _, _, hmv1, LzStepTo.mk' hMm hsn1 hfr1 hlands,
      Relation.ReflTransGen.single ⟨hmv2, LzStepTo.quiet rfl hgm2.symm⟩,
      fun _ _ _ => rfl, hat₁.mono_names hsub hρ', hrec⟩

end

end SSA.V7f394f5c.SC.Pool
