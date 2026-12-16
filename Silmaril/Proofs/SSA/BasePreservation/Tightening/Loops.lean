module

public import Silmaril.Proofs.SSA.BasePreservation.Tightening.Entries

/-! Keep the existing well-founded variant when tightening a loop's exit.
See Neel Krishnaswami, `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section

namespace SSA.BasePreservation.Tightening.Proofs
open Ref Nom SSA.Std SepAlg BaseStructure Conservativity.Sequential
open Silmaril.SSA.RestrictiveExits.Sequential

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
  {A B : sig.Ty} {μ : Mode}

variable {j : sig.LTy} {L : LTyR (model N) Γ l} {K : LTyR (model N) Γ k}
  {s : RTm (model N) Γ l (.lab k)} {t : RTm (model N) Γ (.prod k j) (.lab j)}

def BothLab (μ : Mode) (L : LTyR (model N) Γ l) (s : RTm (model N) Γ l (.lab k))
    (K : LTyR (model N) Γ k) :=
  ∀ B (X : LTyR (model N) Γ l) (Y : LTyR (model N) Γ k),
    (∀ γ, Y.at γ ≤ wp (specs N) B s γ (X.at γ)) → Core (.lab μ (mix L X) s (mix K Y))

theorem mix_right (M X Y : LTyR (model N) Γ l) (h : ∀ γ, Y.at γ ≤ X.at γ) :
    SubD (mix M X) (mix M Y) :=
  sub_mix _ _ fun γ e => by rw [mix_at, mix_at]; exact Set.inter_subset_inter_right _ (h γ e)

theorem ex_mix (M : LTyR (model N) (A :: Γ) l) (Y : LTyR (model N) Γ l) :
    SubD (mix M Y.wk).ex (mix M.ex Y) := by
  apply sub_mix
  intro γ x
  rw [mix_at, LTyR.at_ex, LTyR.at_ex]
  rintro h ⟨⟨a, ha⟩, hy⟩
  refine ⟨a, ?_⟩
  rw [mix_at, LTyR.at_wk]
  exact ⟨ha, hy⟩

theorem lab_wk (X : LTyR (model N) Γ l) (Y : LTyR (model N) Γ k)
    (h : ∀ γ, Y.at γ ≤ wp (specs N) B s γ (X.at γ)) :
    ∀ δ : (model N).env (A :: Γ), Y.wk.at δ ≤ wp (specs N) B s.wk δ (X.wk.at δ) := by
  rintro ⟨γ, a⟩
  rw [wk_at, wk_at, RTm.wk, wp_ren, Model.renEnv_wk]
  exact h γ

private theorem invariant (X : LTyR (model N) Γ l) (U : LTyR (model N) Γ k)
    (V : LTyR (model N) Γ j) (hu : ∀ γ, U.at γ = wp (specs N) B s γ (X.at γ))
    (hv : ∀ γ, V.at γ = wp (specs N) B (.fix s t) γ (X.at γ)) :
    ∀ γ, V.at γ ≤ wp (specs N) B t γ ((U.prod V).at γ) := by
  intro γ
  rw [prod_at, hu, hv, wp]
  apply (greatest_unroll ?_).le
  intro P Q h
  apply wp_mono
  intro x
  cases x with
  | inl => exact le_rfl
  | inr a => exact h a

theorem loop {M : LTyR (model N) Γ j}
    (hs : BothLab .part L s K) (ht : BothLab .part (.prod K M) t M) :
    BothLab .part L (.fix s t) M := by
  intro B X Y hy
  obtain ⟨U, hu⟩ := label X B s
  obtain ⟨V, hv⟩ := label X B (.fix s t)
  exact .subLab (by decide)
    (.fix (by decide) (hs B X U fun γ => (hu γ).le) (ht B _ V (invariant X U V hu hv)))
    (mix_right M V Y fun γ => (hy γ).trans (hv γ).ge)

variable (ρ : (model N).ty A → (model N).ty A → Prop)
  (hρ : ∀ (π : FinPerm N) m n, ρ m n → ρ (π • m) (π • n))

private theorem lower_mix (M : LTyR (model N) (A :: Γ) j) (V : LTyR (model N) Γ j) :
    SubD ((mix M V.wk).lower ρ hρ) (mix (M.lower ρ hρ) V.wk) := by
  apply sub_mix
  rintro ⟨γ, n⟩ x
  rw [mix_at, LTyR.at_lower, LTyR.at_lower, LTyR.at_wk]
  rintro h ⟨⟨m, hmn, hm⟩, hv⟩
  refine ⟨m, hmn, ?_⟩
  rw [mix_at, LTyR.at_wk]
  exact ⟨hm, hv⟩

theorem loop_total {M : LTyR (model N) (A :: Γ) j} (wf : WellFounded ρ)
    (hs : BothLab .tot L s K) (ht : BothLab .tot (.prod K.wk (M.lower ρ hρ)) t.wk M) :
    BothLab .tot L (.fix s t) M.ex := by
  intro B X Y hy
  obtain ⟨U, hu⟩ := label X B s
  obtain ⟨V, hv⟩ := label X B (.fix s t)
  have body := ht B _ _ (lab_wk _ _ (invariant X U V hu hv))
  have narrow : SubD (.prod (mix K U).wk ((mix M V.wk).lower ρ hρ))
      (mix (.prod K.wk (M.lower ρ hρ)) (U.prod V).wk) := by
    rw [← mix_wk]
    exact .prod (SubD.refl _) (lower_mix ρ hρ M V)
  have d := On.fixTotal (by decide) ρ hρ wf (hs B X U fun γ => (hu γ).le)
    (.narrowLab (by decide) body narrow)
  exact .subLab (by decide) (.subLab (by decide) d (ex_mix M V))
    (mix_right M.ex V Y fun γ => (hy γ).trans (hv γ).ge)

end SSA.BasePreservation.Tightening.Proofs
