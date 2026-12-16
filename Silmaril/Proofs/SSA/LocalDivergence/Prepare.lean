module

public import Silmaril.SSA.LocalDivergence.Stationary.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Switch

/-! Unfold just enough feedback rounds for the scheduled actor to step.
Krishnaswami's finite projected comparison removes those rounds on
the target side, in the presence of all other threads. -/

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
theorem prepare (hsd : sd ⊆ D)
    (h : Sync M sem (Tree.dagger c) (fun a => Tree.dagger c' (τ a)) t J D ρ σ σ' (E.part q))
    (hk : Known E D σ' q) (hg : Good M sem D σ' (E.part q))
    {s : A} {v : Cfg A S W F X} (ht : Step M sem σ (E.part q) s B N v) :
    ∃ ρ₁ σ₁, (∀ a p, ρ₁.pool.val s ≠ some (Tree.ret (Sum.inr a), p)) ∧
      Sync M sem (Tree.dagger c) (fun a => Tree.dagger c' (τ a)) t J D ρ₁ σ σ₁ (E.part q) ∧
      Known E D σ₁ q ∧ Good M sem D σ₁ (E.part q) ∧
      (∀ r, DivAt M sem E D σ₁ q r → DivAt M sem E D σ' q r) := by
  by_cases hb : ∃ a p, ρ.pool.val s = some (Tree.ret (Sum.inr a), p)
  swap
  · exact ⟨ρ, σ', fun a p he => hb ⟨a, p, he⟩, h, hk, hg, fun _ hd => hd⟩
  obtain ⟨a, p, hb⟩ := hb
  have eq := (h.no_inr hb).1
  subst s
  obtain ⟨hi, ha, hl, hr⟩ := returns h hb
  obtain ⟨n, hn⟩ := Tree.rounds_ne_ret_inr (ht.ne_bot hl)
  let w := Tree.rounds c n a
  let u := Tree.cutOff c (fun a => Tree.dagger c' (τ a)) n a
  have le := Le.unif_cutOff H hle n hsd ha hi
  have hk' := hk.setThr hr le.safe.supports
  have hg' := hg.setThr hr le.safe subset_rfl (stopOk_empty _)
  have hL := h.left.setThr t (show Bnd (Tree.dagger c) w (Tree.dagger c a)
    from Tree.dagger_rounds c n a) p
  rw [Cfg.setThr_self hl] at hL
  have hR := h.right.setThr t (show Bnd (fun a => Tree.dagger c' (τ a)) w u from rfl) p
  have hsafe : M.SafeD sem (syncPost t J t) (ρ.stopPost sem t) D w p :=
    (safeD_rounds H.hcs H.hc n hsd ha hi).conseq
      (by rintro _ ⟨x, r⟩ hx z rfl; exact ⟨rfl, hx⟩) (fun _ => Set.empty_subset _)
  have hsh := h.shadow.of_setThr (syncPost_mono H.hJ) rfl subset_rfl subset_rfl
    (hL.fits_iff.mp h.good.fits) (fun _ _ he => he) hsafe
  refine ⟨_, _, ?_, ⟨hsh, hL, hR, h.good⟩, hk', hg', ?_⟩
  · intro z r hz
    change (ρ.pool.insert t _).val t = _ at hz
    rw [FMap.val_insert_self] at hz
    exact hn n le_rfl z (Prod.mk.inj (Option.some.inj hz)).1
  intro r hd
  have hnew : (σ'.setThr t u p).pool.val t = some (u, p) := FMap.val_insert_self _ _ _
  have hd' := (Le.replace H.hW H.hM H.hE H.hI H.hsem le subset_rfl hnew hk' hg').2.2.1 r hd
  rwa [Cfg.setThr_setThr, Cfg.setThr_self hr] at hd'

end SSA.LocalDivergence.Proofs
