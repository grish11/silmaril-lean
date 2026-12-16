module

public import Silmaril.SSA.LocalDivergence.Stationary.Defs

/-! Divergence of all finite approximations in one fixed context. The finite
bind argument reverses the orientation of Neel Krishnaswami’s comparison
of bottom cuts. See the pool comparison guide for attribution. -/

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

include H hle in
theorem cut_order (n : ℕ) (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set A) (Tree.ret a : Tree (thrSigF A F S).R Y)) (hj : (a, p) ∈ J D) :
    Le M sem D (Tree.cutOff c (fun _ => ⊥) n a) (Tree.cutOff c' (fun _ => ⊥) n (τ a)) p := by
  let f : X ⊕ Z → Tree (thrSigF A F S).R X := Sum.elim Tree.ret fun _ => ⊥
  have hres : FunSupports (↑sd : Set A) f := by
    intro π hπ z
    cases z with
    | inl x => exact Tree.smul_ret π x
    | inr z => exact Tree.smul_bot π
  have hloop : ∀ K (x : X ⊕ Z) p', D ⊆ K →
      Supports (↑K : Set A) (Tree.ret x : Tree (thrSigF A F S).R (X ⊕ Z)) →
      (x, p') ∈ sumPost Set.univ (J' K) → SafeRet M sem K (f x) p' := by
    intro K x p' _ hx _
    cases x with
    | inl x => exact Machine.safeD_ret (Machine.supports_ret_inl.mp hx) trivial
    | inr z => exact Machine.safeD_bot _ _ _ _
  have he : Tree.cutOff c (fun _ => ⊥) n a =
      Tree.bind (Tree.bind (Tree.rounds c n a) (Tree.rmap τ)) f :=
    (Tree.rmap_bind τ (Tree.rounds c n a) Tree.ret fun _ : Z => ⊥).symm
  rw [he]
  exact Le.bind_left H.hW H.hM H.hE H.hI H.hsem hres hsd (Le.rounds_unif H hle n hsd ha hj)
    (Machine.SafeD.bind hres hsd (H.safe_rounds_rmap n hsd ha hj) hloop)
    (Machine.SafeD.bind hres hsd (H.safe_rounds' n hsd ha hj) hloop)

private def fixed (E : Env A W F X) : Env A W F X := ⟨E.Q, E.part, fun _ _ _ _ _ _ => False⟩

private instance : MulAction (FinPerm A) (fixed E).Q := inferInstanceAs (MulAction (FinPerm A) E.Q)

include H in
private theorem replace_fixed {u v : Tree (thrSigF A F S).R X} (hle : Le M sem D u v p)
    (ht : σ.pool.val t = some (u, p)) (hk : Known E D σ q) (hg : Good M sem D σ (E.part q))
    (hd : (sys M sem E).Div (D, σ, q)) : (sys M sem E).Div (D, σ.setThr t v p, q) := by
  have hN : (fixed E).Named D :=
    ⟨hk.env.part, fun _ _ _ _ _ _ _ _ he => he.elim, fun _ _ _ _ _ _ he => he.elim,
      fun _ _ _ _ _ _ _ _ _ he => he.elim, fun _ _ _ _ _ _ he => he.elim⟩
  have hK : Known (fixed E) D σ q := ⟨hN, hk.pool, hk.state⟩
  obtain ⟨K, w, hr, hv⟩ := (Le.replace H.hW H.hM H.hE H.hI H.hsem hle subset_rfl ht hK hg).2.2.1
    q ⟨D, σ, .refl _, hd⟩
  have hh : (sys M sem (fixed E)).SReach (D, σ.setThr t v p, q) (K, w, q) :=
    Relation.ReflTransGen.mono (by
      rintro _ _ (hs | ⟨_, hm⟩)
      · exact hs
      cases hm with | mk _ he _ _ _ => exact he.elim) _ _ hr
  exact Sys.Div.of_sreach hh hv

omit [∀ k, Nominal A (S.Arg k)] [Nominal A Y] [Nominal A X] [MulAction (FinPerm A) E.Q] in
theorem approx_div (h : PRel (BotCut c) Eq σ' σ)
    (hd : (sys M sem E).Div (D, σ, q)) : (sys M sem E).Div (D, σ', q) := by
  refine ⟨fun v => ∃ σ, PRel (BotCut c) Eq v.2.1 σ ∧ (sys M sem E).Div (v.1, σ, v.2.2),
    ⟨σ, h, hd⟩, ?_⟩
  rintro ⟨D, u, q⟩ ⟨σ, h, hd⟩
  by_cases hb : u.AtBot
  · exact .inl hb
  have head {t v r} (ht : u.pool.val t = some (v, r)) {w} (hw : σ.pool.val t = some (w, r)) :
      Head (BotCut c) Eq v w := by
    obtain ⟨w', hw', hl⟩ := h.thr ht
    have eq := (Prod.mk.inj (Option.some.inj (hw'.symm.trans hw))).1
    subst w'
    exact head_botCut hl fun e => hb ⟨t, r, e ▸ ht⟩
  rcases hd.unfold with ⟨t, r, ht⟩ | ⟨_, he, hd⟩
  · obtain ⟨v, hv, _⟩ := h.thr' ht
    have hh := head hv ht
    generalize ee : (⊥ : Tree (thrSigF A F S).R X) = w at hh
    cases hh with
    | ret => exact (Tree.bot_ne_ret _ ee).elim
    | node => exact (Tree.bot_ne_node _ _ ee).elim
  cases he with
  | mk hf hs hd' =>
    obtain ⟨_, hs', hr⟩ := hs.rel h.flip (fun _ _ _ hw ht _ => (head ht hw).flip)
    exact .inr ⟨_, .mk (h.fitsAt_iff.mp hf) hs' hd', _, hr.flip, hd⟩

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [DecidableEq A] [NomSepAlg A W] [Nominal A F] [Infinite A] [Nominal A X] [Nominal A Y] in
private theorem cut_self (σ : Cfg A S W F X) : PRel (BotCut c) Eq σ σ := by
  refine ⟨rfl, rfl, fun t => ?_, fun t => ?_, rfl⟩
  · cases ht : σ.pool.val t with
    | none => exact .inl ⟨rfl, rfl⟩
    | some v =>
      refine .inr ⟨v, v, rfl, rfl, ?_, rfl⟩
      refine ⟨Tree.bind v.1 (fun x => Tree.ret (Sum.inl x)), 0, ?_, ?_⟩ <;>
        simp only [Tree.bind_assoc, Tree.ret_bind, Sum.elim_inl, Tree.bind_ret]
  cases σ.out.val t with
  | none => exact .inl ⟨rfl, rfl⟩
  | some v => exact .inr ⟨v, v, rfl, rfl, rfl, rfl⟩

include H hle in
theorem stationary_cuts (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set A) (Tree.ret a : Tree (thrSigF A F S).R Y)) (hj : (a, p) ∈ J D)
    (ht : σ.pool.val t = some (Tree.dagger c a, p))
    (hk : Known E D σ q) (hg : Good M sem D σ (E.part q)) (hd : (sys M sem E).Div (D, σ, q))
    (n : ℕ) :
    (sys M sem E).Div (D, σ.setThr t (Tree.cutOff c' (fun _ => ⊥) n (τ a)) p, q) := by
  have hc := cut_order H hle n hsd ha hj
  have hb : BotCut c (Tree.cutOff c (fun _ => ⊥) n a) (Tree.dagger c a) :=
    ⟨Tree.ret (Sum.inr a), n, by rw [Tree.ret_bind]; rfl, by rw [Tree.ret_bind]; rfl⟩
  have hr := (cut_self σ).setThr t hb p
  rw [Cfg.setThr_self ht] at hr
  have hd' := approx_div hr hd
  have hv := replace_fixed H hc (FMap.val_insert_self _ _ _)
    (hk.setThr ht hc.safe.supports) (hg.setThr ht hc.safe subset_rfl (stopOk_empty _)) hd'
  rwa [Cfg.setThr_setThr] at hv

include H hle in
theorem autonomous_cuts (hl : ∀ x, M.LocalAct x) (h : Separation M sem J sd c c' τ E t D σ q a p) :
    (autonomous M sem).Div (D, σ) ∧
    (∀ n, (autonomous M sem).Div (D, σ.setThr t (Tree.cutOff c' (fun _ => ⊥) n (τ a)) p)) ∧
    ¬ (autonomous M sem).Div (D, σ.setThr t (Tree.dagger c' (τ a)) p) := by
  have frame := h.known.env.supp_part subset_rfl h.known.state
  have change_tree {u : Tree (thrSigF A F S).R X} (hs : SafeRet M sem D u p) :=
    suffix H.hW hl (h.good.setThr h.thread hs subset_rfl (stopOk_empty _))
      (h.known.setThr h.thread hs.supports).pool frame
  refine ⟨(suffix H.hW hl h.good h.known.pool frame).mp h.diverges, ?_, ?_⟩
  · intro n
    exact (change_tree (cut_order H hle n h.params h.entry h.inv).safe').mp
      (stationary_cuts H hle h.params h.entry h.inv h.thread h.known h.good h.diverges n)
  intro hv
  have hs := Machine.SafeD.dagger H.hcs' H.hc' h.params
    (supports_ret_image H.hτs h.params h.entry) (H.hτJ D a p h.inv)
  exact h.fails ⟨_, _, .refl _, (change_tree hs).mpr hv⟩

end SSA.LocalDivergence.Proofs
