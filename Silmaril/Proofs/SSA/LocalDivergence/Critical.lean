module

public import Silmaril.SSA.LocalDivergence.Critical.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Limit

/-! Reaching a single instruction where choices of late cuts must conflict. -/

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

variable (H : UnifHyp M sem J J' sd c c' τ) {ρ : Cfg A S W F (X ⊕ Z)}

include H in
private theorem critical_reached (hsd : sd ⊆ D) (hk : Known E D σ q)
    (h : Family M sem E J' c' t D ρ σ q) (hn : ¬ (sys M sem E).Div (D, σ, q)) :
    ∃ K u v, (sys M sem E).SReach (D, σ, q) (K, v, q) ∧ sd ⊆ K ∧
      Critical M sem E J' c' t K u v q := by
  by_contra! avoid
  apply hn
  refine ⟨fun x => ∃ K u v, x = (K, v, q) ∧ (sys M sem E).SReach (D, σ, q) x ∧ sd ⊆ K ∧
      Known E K v q ∧ Family M sem E J' c' t K u v q,
    ⟨_, _, _, rfl, .refl, hsd, hk, h⟩, ?_⟩
  rintro _ ⟨K, u, v, rfl, hr, hsd, hk, h⟩
  by_cases hb : v.AtBot
  · exact .inl hb
  obtain ⟨w, h, he⟩ := normalize H hsd h hb
  have hv : ¬ (sys M sem E).Div (K, v, q) := fun hd => hn (Sys.Div.of_sreach hr hd)
  have next : ∃ s B N y, Step M sem w (E.part q) s B N y ∧ Disjoint B K ∧
      ∀ n, LateCut M sem E c' (K ∪ N) y q n := by
    by_contra! none
    exact avoid K w v hr hsd ⟨hk, h.shadow, h.sup, h.uncut, he, hv, h.cuts, none⟩
  obtain ⟨s, B, N, y, hs, hd, hc⟩ := next
  obtain ⟨v', hs', h⟩ := advance H hk h he hs hd hc
  exact .inr ⟨_, hs', _, _, _, rfl, hr.tail hs', hsd.trans Finset.subset_union_left,
    Known.step H.hW hk hs', h⟩

include H in
theorem critical_of_separation
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set A) (Tree.ret a : Tree (thrSigF A F S).R Y) → (a, p) ∈ J D →
      Le M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    (h : Separation M sem J sd c c' τ E t D σ q a p) :
    ∃ K u v, (sys M sem E).SReach (D, σ.setThr t (Tree.dagger c' (τ a)) p, q) (K, v, q) ∧
      sd ⊆ K ∧ Critical M sem E J' c' t K u v q := by
  have hy := supports_ret_image H.hτs h.params h.entry
  have hj := H.hτJ D a p h.inv
  have hv := Machine.SafeD.dagger H.hcs' H.hc' h.params hy hj
  have hk := h.known.setThr h.thread hv.supports
  have hg := h.good.setThr h.thread hv subset_rfl (stopOk_empty _)
  obtain ⟨_, hf⟩ := initial_family H (FMap.val_insert_self _ _ _) hy hj hk hg (fun n => by
    rw [Cfg.setThr_setThr]
    exact stationary_cuts H hle h.params h.entry h.inv h.thread h.known h.good h.diverges n)
  exact critical_reached H h.params hk hf fun hd => h.fails ⟨_, _, .refl _, hd⟩

end SSA.LocalDivergence.Proofs
