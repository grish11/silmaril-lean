module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KMoveFrReal.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KRetB.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KMoveFrLag
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Colours.move Env.liberal LibSt RoundAt Rounds.of_move)
open _root_.SSA.V76b54c82.SC.Pool (fitsAt_unret move_unret)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {F : E.Q → Prop} {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem proof_mfl_out_none {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)]
    {X : Type u} {σ : Cfg 𝔸 S W Fml X} (h : σ.out = FMap.empty) (a : 𝔸) :
    σ.out.val a = none := by
  rw [h]
  rfl

theorem proof_mfl_putOut_ne {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)]
    {X : Type u} {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} {y : X} {p : Part 𝔸 W Fml} :
    ((σ.dropThr t).putOut t y p).out ≠ FMap.empty := by
  intro h
  have h' : ((σ.dropThr t).putOut t y p).out.val t = some (y, p) := by simp [Cfg.putOut]
  rw [h] at h'
  simp [FMap.empty] at h'

theorem proof_mfrRdEnvLagOk : MfrRdEnvLagOk sem M E own G Rs F Jr J J' sd c c' τ := by
  intro H t ot u Ls₁ D σr σr' q q' B N lb z acc l₀ hfr hF _hmv hMv hfit hd ho _hkp _ho' hnc hl
    hbe hσo
  have hW : NomSepAlg.W1 𝔸 W := H.fwd.back.w1
  obtain ⟨p₀, hp₀, v, hv, hv1, hv2⟩ := hfr.head
  obtain ⟨Lt, rfl⟩ : ∃ Lt, Ls₁ = p₀ :: Lt := by
    cases Ls₁ with
    | nil => simp at hp₀
    | cons a L =>
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp₀
      exact ⟨L, by rw [hp₀]⟩
  have hR0 := hfr.rounds.rounds p₀.1 (List.mem_map_of_mem List.mem_cons_self)
  obtain ⟨⟨st, D₁, σ₁, qv⟩, O⟩ := p₀
  simp only at hR0 hv hv1 hv2
  have hout₁ : σ₁.out = FMap.empty := sf_fmap_empty (frel_out_none hR0.rel)
  rcases hv with rfl | ⟨hLt, -, hstv⟩
  · exact absurd (by rw [(Prod.mk.inj hv2).1]; exact hout₁) hσo
  have hLt' : Lt = [] := hLt
  subst hLt'
  cases hstv with
  | @mk _ _ σ₀' _ s₀ B₀ N₀ z₀ hF₀ hst₀ hd₀ =>
  obtain ⟨h1, h2⟩ := Prod.mk.inj hv2
  subst h1 h2
  obtain ⟨y, pp, hy⟩ : ∃ y pp, σ₁.pool.val s₀ = some (Tree.ret y, pp) := by
    by_contra hn
    push Not at hn
    exact hσo ((hst₀.out_eq hn).trans hout₁)
  obtain rfl : t = s₀ := (hR0.valid.ret_id hy).symm
  obtain ⟨-, rfl⟩ := (SSA.SC.Pool.Step.eq_ret hst₀) hy
  have hD₁r : D₁ ⊆ D := (Finset.subset_union_left.trans Finset.subset_union_left).trans hv1
  have ho₁ : σ₁.out.val t = none := proof_mfl_out_none hout₁ t
  have hout' : σr'.out.val t = some (y, pp) := by
    rw [mfr_move_out hMv hnc]
    simp [Cfg.putOut]
  obtain ⟨σ', hMv', ht', ho', rfl⟩ := move_unret hy ho₁ hMv hout'
  have hF' : FitsAt sem σ₁ q.2.1 z := fitsAt_unret hy ho₁ hF
  obtain ⟨z', hz'⟩ := hfit
  have hFz : FitsAt sem σ' q'.2.1 z' := fitsAt_unret ht' ho' hz'
  have hd' : Disjoint B (D₁ ∪ supp (𝔸 := 𝔸) z.1) :=
    hd.mono_right (Finset.union_subset_union_left hD₁r)
  obtain ⟨Du, σu, qu⟩ := u
  obtain ⟨σu', l', hFu, hmE, hmv', hfitu, hdu, hvm, hrel'⟩ :=
    mfr_merge_env (F₀ := fun x : LibSt 𝔸 S W Fml Y E.Q => F x.env) hR0.rel hF' hl hbe hMv'
      ⟨z', hFz⟩ hd'
  simp only at hFu hmE hmv' hfitu hdu hrel' hvm
  have hmu : (sys M sem (Env.liberal M sem E F)).move (Du, σu, qu) acc
      (Du ∪ N ∪ supp (𝔸 := 𝔸) z.1, σu', q'.2.2) := EMove.mk hFu hmE hmv' hfitu hdu
  obtain ⟨L', -, hCL', hfa⟩ := Colours.move hfr.rounds hfr.colours hFu hmE hmv' hfitu hdu
  change List.Forall₂ _ [(st, D₁, σ₁, q)] L' at hfa
  obtain ⟨a, L'', h0, hfa', rfl⟩ := List.forall₂_cons_left_iff.1 hfa
  obtain rfl : L'' = [] := List.forall₂_nil_left_iff.1 hfa'
  have hr : (sys M sem ((Env.liberal M sem E F).resume M sem (Tree.go c) fun x => F x.env)).Reach
      (D₁, σ₁, q) (D₁ ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ', q') :=
    Relation.ReflTransGen.single (Or.inr ⟨acc, hvm⟩)
  have hR0' : RoundAt M sem (Env.liberal M sem E F) c (fun q => F q.env)
      (fun D => sumPost Set.univ (J D)) (fun _ => ∅) t st
      (Du ∪ N ∪ supp (𝔸 := 𝔸) z.1, σu', q'.2.2) (D₁ ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ', q') :=
    ⟨hR0.start, hR0.sup, hR0.fits, hR0.reach.trans hr, hR0.valid.reach hr, hrel'⟩
  have hsz : supp (𝔸 := 𝔸) z'.1 ⊆ D₁ ∪ N ∪ supp (𝔸 := 𝔸) z.1 :=
    (hR0'.known hW).supp_whole hFz
  have hstw : (sys M sem (Env.goOn M sem E F (Tree.go c))).step
      (D₁ ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ', q')
      (D₁ ∪ N ∪ supp (𝔸 := 𝔸) z.1 ∪ ∅ ∪ supp (𝔸 := 𝔸) z'.1, (σ'.dropThr t).putOut t y pp, q') :=
    EStep.mk hFz (Step.ret ht') (by simp)
  have hpool0 : σ'.pool = σ₁.pool := hMv'.ids.1
  refine ⟨_, [(st, (D₁ ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ', q'))], acc, hmu,
    ⟨rfl, Rounds.of_move hfr.rounds hmu fun e he => ?_, mfr_colours_head hCL' ?_,
      ⟨_, rfl, _, Or.inr ⟨rfl, proof_mfl_putOut_ne, hstw⟩, ?_, rfl⟩,
      by show t ∈ σu'.pool.dom; rw [hmv'.ids.1]; exact hfr.tin, ?_⟩, ?_, ?_⟩
  · obtain rfl := List.mem_singleton.1 he
    exact hR0'
  · obtain ⟨-, σ₁', x', -, -, he2, -, hp, -⟩ := h0
    rw [he2]
    exact hpool0.trans hp.symm
  · refine Finset.union_subset (Finset.union_subset ?_ (fun _ h => by simp at h)) ?_
    · exact Finset.union_subset_union_left (Finset.union_subset_union_left hD₁r)
    · exact hsz.trans (Finset.union_subset_union_left (Finset.union_subset_union_left hD₁r))
  · refine mfr_empty fun b hb => ?_
    rw [← frel_rest_out hrel'] at hb
    change b ∈ q'.1.out.dom at hb
    rw [ho] at hb
    simp [FMap.empty] at hb
  · exact mfr_P_forall₂ (List.Forall₂.cons hpool0 List.Forall₂.nil)
  · intro i hi hi'
    obtain rfl : i = 0 := by simpa using hi
    exact ⟨rfl, B, N, z, lb, l₀, acc, q', hF', hl, hbe, hMv', hd', rfl⟩

end

end SSA.V7f394f5c.SC.Pool
