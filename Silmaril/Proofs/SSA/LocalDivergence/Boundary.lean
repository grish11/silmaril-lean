module

public import Silmaril.SSA.LocalDivergence.Stationary.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Switch
import Silmaril.Proofs.SSA.LocalDivergence.Prepare

/-! Extract one reachable, stationary feedback boundary from a failed comparison. -/

public section
namespace SSA.LocalDivergence.Proofs
universe u
open Nom Pool SepAlg
open scoped ProdAlg
variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [Nominal A X]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D B N : Finset A} {σ σ' : Cfg A S W F X} {g g' : Part A W F} {t : A}
variable {E : Env A W F X} [MulAction (FinPerm A) E.Q] {q q' : E.Q} {p : Part A W F}
  {Y Z : Type u} [Nominal A Y] [Nominal A Z]
  {J : Finset A → Set (Y × Part A W F)} {J' : Finset A → Set (Z × Part A W F)}
  {sd : Finset A} {c : Y → Tree (thrSigF A F S).R (X ⊕ Y)}
  {c' : Z → Tree (thrSigF A F S).R (X ⊕ Z)} {τ : Y → Z} {a : Y}

variable {ρ : Cfg A S W F (X ⊕ Y)}
  (H : UnifHyp M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set A) (Tree.ret a : Tree (thrSigF A F S).R Y) → (a, p) ∈ J D →
      Le M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)

private abbrev St (S : ActSig.{u}) (E : Env A W F X) := Finset A × Cfg A S W F X × E.Q

omit [MulAction (FinPerm A) E.Q] [Nominal A X] [∀ k, Nominal A (S.Arg k)] in
private theorem prefix_div {u v : St S E} (hr : (sys M sem E).Reach u v)
    (hd : DivAt M sem E v.1 v.2.1 v.2.2 q') : DivAt M sem E u.1 u.2.1 u.2.2 q' := by
  obtain ⟨K, w, hv, hd⟩ := hd
  exact ⟨K, w, hr.trans hv, hd⟩

variable {origin : Finset A × Cfg A S W F X × E.Q}
variable
    (hno : ∀ D σ a p, (sys M sem E).Reach origin (D, σ, q') →
      ¬ Separation M sem J sd c c' τ E t D σ q' a p)

include H origin hno in
private theorem stationary (hsd : sd ⊆ D)
    (h : Sync M sem (Tree.dagger c) (fun a => Tree.dagger c' (τ a)) t J D ρ σ σ' (E.part q'))
    (hk : Known E D σ q') (hr : (sys M sem E).Reach origin (D, σ, q'))
    (hd : (sys M sem E).Div (D, σ, q')) : DivAt M sem E D σ' q' q' := by
  apply Classical.byContradiction
  intro hn
  apply hn
  refine ⟨_, _, .refl _, fun v => ∃ D ρ σ σ', v = (D, σ', q') ∧ sd ⊆ D ∧
    Sync M sem (Tree.dagger c) (fun a => Tree.dagger c' (τ a)) t J D ρ σ σ' (E.part q') ∧
    Known E D σ q' ∧ (sys M sem E).Reach origin (D, σ, q') ∧
    (sys M sem E).Div (D, σ, q') ∧ ¬ DivAt M sem E D σ' q' q',
    ⟨_, _, _, _, rfl, hsd, h, hk, hr, hd, hn⟩, ?_⟩
  rintro _ ⟨D, ρ, σ, σ', rfl, hsd, hs, hk, hr, hd, hn⟩
  have avoid : ∀ a p, ρ.pool.val t ≠ some (Tree.ret (Sum.inr a), p) := by
    intro a p he
    obtain ⟨hi, ha, hl, _⟩ := returns hs he
    have ht := Machine.SafeD.dagger H.hcs' H.hc' hsd
      (supports_ret_image H.hτs hsd ha) (H.hτJ D a p hi)
    exact hno D σ a p hr ⟨hsd, ha, hi, hl, hk, hs.good, hd,
      fun hv => hn ((switched H.hW hs hk he ht).divAt q' hv)⟩
  rcases hd.unfold with hb | ⟨_, he, hv⟩
  · exact .inl (hs.atBot avoid hb)
  have hk' := Known.step H.hW hk he
  have hr' := hr.trans (.step he)
  cases he with
  | mk hf ht hd =>
    obtain ⟨_, _, ht', hs'⟩ := hs.step H.hJ avoid ht (Disjoint.mono_right Finset.subset_union_left hd)
    have he' := EStep.mk (part := E.part) (hs.right.fitsAt_iff.mpr (hs.left.fitsAt_iff.mp hf)) ht' hd
    refine .inr ⟨_, he', _, _, _, _, rfl,
      (hsd.trans Finset.subset_union_left).trans Finset.subset_union_left,
      hs'.mono H.hJ Finset.subset_union_left, hk', hr', hv, ?_⟩
    exact fun h => hn (prefix_div (.step he') h)

include H hle hno in
private theorem walk {u : St S E} {K : Finset A} {v : Cfg A S W F X}
    (path : (sys M sem E).Reach u (K, v, q')) (hd : (sys M sem E).Div (K, v, q'))
    (hsd : sd ⊆ u.1)
    (h : Sync M sem (Tree.dagger c) (fun a => Tree.dagger c' (τ a)) t J u.1 ρ u.2.1 σ' (E.part u.2.2))
    (hk : Known E u.1 u.2.1 u.2.2) (hr : (sys M sem E).Reach origin u)
    (hk' : Known E u.1 σ' u.2.2) (hg : Good M sem u.1 σ' (E.part u.2.2)) :
    DivAt M sem E u.1 σ' u.2.2 q' := by
  induction path using Relation.ReflTransGen.head_induction_on generalizing ρ σ' with
  | refl => exact stationary H hno hsd h hk hr hd
  | @head u w he _ ih =>
    rcases he with ht | ⟨b, ht⟩
    · have hnext := Known.step H.hW hk ht
      have hr' := hr.trans (.step ht)
      cases ht with
      | mk hf hs hd =>
        obtain ⟨ρ₁, σ₁, hn, h₁, hk₁, hg₁, back⟩ := prepare H hle hsd h hk' hg hs
        obtain ⟨_, _, ht', hs'⟩ := sync_actor H.hJ h₁ hn hs (Disjoint.mono_right Finset.subset_union_left hd)
        have he' := EStep.mk (part := E.part) (h₁.right.fitsAt_iff.mpr (h₁.left.fitsAt_iff.mp hf)) ht' hd
        apply back q'
        apply prefix_div (.step he')
        exact ih ((hsd.trans Finset.subset_union_left).trans Finset.subset_union_left)
          (hs'.mono H.hJ Finset.subset_union_left) hnext hr' (Known.step H.hW hk₁ he') (EStep.good he' hg₁)
    have hnext := Known.move hk ht
    have hr' := hr.trans (.move ht)
    cases ht with
    | mk hf he hm hf' hd =>
      obtain ⟨_, _, hm', hs', _⟩ := h.move H.hJ hm hf'
      have he' := EMove.mk (part := E.part) (mv := fun q B N l q' => E.move q B N l b q')
        (h.right.fitsAt_iff.mpr (h.left.fitsAt_iff.mp hf)) he hm'
        (hs'.right.fits_iff.mpr (hs'.left.fits_iff.mp hf')) hd
      apply prefix_div (.move (b := b) he')
      exact ih ((hsd.trans Finset.subset_union_left).trans Finset.subset_union_left)
        (hs'.mono H.hJ (Finset.subset_union_left.trans Finset.subset_union_left))
        hnext hr' (Known.move (M := M) hk' he') (EMove.good he' hg)

include H hle in
theorem reachable_separation {T : Tbl A W F} {o : Option F} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set A) (Tree.ret a : Tree (thrSigF A F S).R Y)) (hj : (a, p) ∈ J D)
    (hs : Start E D T t p o q) (hf : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (hd : DivAt M sem E D (Cfg.one T t (Tree.dagger c a) p o) q q')
    (hn : ¬ DivAt M sem E D (Cfg.one T t (Tree.dagger c' (τ a)) p o) q q') :
    ∃ K σ b r, (sys M sem E).Reach (D, Cfg.one T t (Tree.dagger c a) p o, q) (K, σ, q') ∧
      Separation M sem J sd c c' τ E t K σ q' b r := by
  by_contra! bad
  apply hn
  have hl : SafeRet M sem D (Tree.dagger c a) p := Machine.SafeD.dagger H.hcs H.hc hsd ha hj
  have hr : SafeRet M sem D (Tree.dagger c' (τ a)) p :=
    Machine.SafeD.dagger H.hcs' H.hc' hsd (supports_ret_image H.hτs hsd ha) (H.hτJ D a p hj)
  obtain ⟨_, _, path, hd⟩ := hd
  let u := Tree.rounds c 0 a
  have hu : Tree.bind u (Sum.elim Tree.ret (Tree.dagger c)) = Tree.dagger c a :=
    (Tree.dagger_rounds c 0 a).symm
  have h := Sync.one (d := Tree.dagger c) (d' := fun a => Tree.dagger c' (τ a))
    (safeD_rounds H.hcs H.hc 0 hsd ha hj) (hu.symm ▸ hl) (stopOk_empty o) (hu.symm ▸ hf)
  simp only [Tree.rounds, Tree.ret_bind, Sum.elim_inr] at h
  have h' : Sync M sem (Tree.dagger c) (fun a => Tree.dagger c' (τ a)) t J D
      (Cfg.one T t u p o) (Cfg.one T t (Tree.dagger c a) p o)
      (Cfg.one T t (Tree.dagger c' (τ a)) p o) (E.part q) := by
    refine ⟨⟨h.shadow.fits, fun s w r hw => ?_⟩, h.left, h.right, h.good⟩
    exact (h.shadow.safe s w r hw).conseq
      (fun _ _ hx z he => ⟨(hx z he).1, (hx z he).2.2.2⟩) (fun _ => subset_rfl)
  exact walk H hle bad path hd hsd h' (hs.known hl.supports) (.refl _) (hs.known hr.supports)
    (hr.good_one (fits_one_iff.mp hf))

end SSA.LocalDivergence.Proofs
