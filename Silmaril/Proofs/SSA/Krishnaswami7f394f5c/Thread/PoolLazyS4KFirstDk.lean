module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4K.Thms
public import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEStepB.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KFirstDk
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V292a0645.SC.Pool (supports_lzOf)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt LzSt.seen_subset LzSt.start)
open _root_.SSA.V2d0080c6.SC.Pool (PEStep.lk_part_supp PEStep.th_part_supp)
open _root_.SSA.V96c4f21a.SC.Pool (NotGiven)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem proof_supports_one_parts {X : Type u} [Nominal 𝔸 X] {sp : Finset 𝔸} {T : Tbl 𝔸 W Fml}
    {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {o : Option Fml}
    (h : Supports (↑sp : Set 𝔸) (Cfg.one T t c p o)) :
    Supports (↑sp : Set 𝔸) c ∧ supp (𝔸 := 𝔸) p ⊆ sp ∧ t ∈ sp ∧ supp (𝔸 := 𝔸) o ⊆ sp ∧
      Supports (↑sp : Set 𝔸) T := by
  obtain ⟨ht, hc, hp⟩ := Cfg.supports_thr (σ := Cfg.one T t c p o) h
    (FMap.val_single_self t (c, p))
  refine ⟨hc, hp, ht, ?_, Cfg.supports_tbl h⟩
  cases o with
  | none => rw [supp_none]; exact Finset.empty_subset _
  | some Q =>
    rw [supp_some]
    exact (Cfg.supports_tok (σ := Cfg.one T t c p (some Q)) h
      (FMap.val_single_self t Q)).2

theorem proof_s4FirstDkOk {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
    {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'} :
    S4FirstDkOk M sem E own G Rs F Jr J J' sd c c' τ := by
  intro _ D σr σ g o sn _ _ _ hKl _ _ _ _ _ hfs _ _ _ _ t ot u p hF
  obtain ⟨e, O⟩ := p
  obtain ⟨hθ, hpre, hlz, hreal, hx⟩ := hF.start
  obtain ⟨sp, hsp, hdis⟩ := hF.side
  obtain ⟨hspc, hspp, hspt, hspo, hspT⟩ := proof_supports_one_parts hsp
  have hdD : e.1.D = D := hF.dD
  have hT : e.1.T = σr.toTbl := hF.tbl

  have hsnD : sn ⊆ D := LzSt.seen_subset
    (supports_lzOf (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) hKl.state)
  have hfD : o.free ⊆ D := hfs.trans hsnD

  have hxlk : O.x.pool.lk.dom = ∅ := by rw [hx]; rfl
  have hxth : ∀ a, O.x.pool.th.val a = none := by intro a; rw [hx]; rfl
  have hrp : ∀ a, a ∉ O.r.2.2.1.pool.dom := by
    intro a; rw [hreal]; exact FMap.not_mem_dom_iff.2 rfl
  have hmem : ∀ pi ∈ [(e, O)], pi = (e, O) := fun pi h => List.mem_singleton.1 h
  refine
    { i2 := List.pairwise_singleton _ _
      i2k := fun pi h => absurd h List.not_mem_nil
      i3 := ?_
      i4 := ?_
      i4k := ?_
      i5 := ?_
      i6 := ?_
      i6k := ?_
      restPriv := fun a ha => absurd ha (FMap.not_mem_dom_iff.2 rfl)
      restPrivR := fun pi h a ha => absurd (by rw [hmem pi h] at ha; exact ha) (hrp a)
      preKn := fun b hb => absurd hb List.not_mem_nil }
  ·
    intro pi h n hn
    rw [hmem pi h]
    have hn' : n ∈ o.free := by simpa [LzSt.start] using hn
    show NotGiven M sem G F c c' τ Jr t e O (O.θ n)
    rw [hθ]
    refine ⟨sp, hspc, hspp, hspt, hspo, Finset.disjoint_right.1 hdis hn',
      by rw [hdD]; exact hfD hn', ?_⟩
    rw [← hlz]
    exact Relation.ReflTransGen.refl
  ·
    intro pi h
    rw [hmem pi h]
    intro g₀ g' σ' _ _ ℓ hℓ
    exfalso
    rw [Finset.mem_sdiff, hxlk] at hℓ
    exact Finset.notMem_empty ℓ hℓ.1
  ·
    intro g₀ g' σ' _ _ ℓ hℓ
    exfalso
    exact Finset.notMem_empty ℓ (Finset.mem_sdiff.1 hℓ).1
  ·
    have hT' : Supports (↑sp : Set 𝔸) σr.toTbl := hT ▸ hspT
    refine ⟨fun ℓ n e' he hn hfree => ?_, fun a n e' he hn hfree => ?_⟩
    · exfalso
      have hfree' : n ∈ o.free := by simpa [LzSt.start] using hfree
      exact Finset.disjoint_left.1 hdis
        (PEStep.lk_part_supp (T := σr.toTbl) hT' he hn) hfree'
    · exfalso
      have hfree' : n ∈ o.free := by simpa [LzSt.start] using hfree
      exact Finset.disjoint_left.1 hdis
        (PEStep.th_part_supp (T := σr.toTbl) hT' he hn) hfree'
  ·
    intro L₁ L₂ pi hL
    have hpi : pi = (e, O) := by
      cases L₁ with
      | nil => exact (List.cons.inj hL).1.symm
      | cons _ L₁ => simp at hL
    subst hpi
    refine ⟨fun ℓ h => ?_, fun a Q' p₀ h => ?_⟩
    · rw [hxlk] at h; exact absurd h (Finset.notMem_empty ℓ)
    · rw [hxth a] at h; cases h
  ·
    refine ⟨fun ℓ h => absurd h (Finset.notMem_empty ℓ), fun a Q' p₀ h => ?_⟩
    cases h

end

end SSA.V7f394f5c.SC.Pool
