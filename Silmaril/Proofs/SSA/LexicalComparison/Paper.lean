module

public import Silmaril.SSA.LexicalComparison.Targets.Thms
public import Silmaril.SSA.LexEquations.Closure.Thms
import Silmaril.SSA.Krishnaswami.Ord.RegRen.Thms

/-! Derive distribution and dead where from unextended lexical CFG η and β₂. -/

public section

namespace SSA.LexicalComparison.Proofs

open LexEquations Rgn

variable {S : Sig} {Γ K L N : Ctx S} {ε : Eff} {A B : S.Ty}

private theorem eta (r : Rgn S Γ (N ++ L)) (W : Blocks S Γ L N)
    (h : IsPaper (.wh N r W)) : RegionEq (.wh N r W) (r.lsubst (cfgs W)) :=
  .step (.cfg_eta r W) h (h.1.lsubst _ fun _ _ => ⟨trivial, fun _ x => (h.2 x).ren _⟩)

private theorem wk_cfgs (W : Blocks S Γ L N) :
    (cfgs W).wk (B := B) = cfgs (fun _ x => (W x).ren Ren.wk.lift) := by
  funext A x
  simp only [LSubst.wk, cfgs, Rgn.ren, Tm.ren, Ren.lift,
    Rgn.ren_ren, ← Ren.lift_comp, Ren.wk_comp_lift]

theorem paper_wh_let (a : Tm S ε Γ A) (r : Rgn S (A :: Γ) (N ++ L))
    (W : Blocks S Γ L N) (h : IsPaper (.wh N (.let_ a r) W)) :
    RegionEq (.wh N (.let_ a r) W) (.let_ a (.wh N r fun _ x => (W x).ren Ren.wk.lift)) := by
  refine (eta _ _ h).trans ?_
  rw [lsubst, wk_cfgs]
  exact .let_congr (.refl _ h.1.1)
    (eta r (fun _ x => (W x).ren Ren.wk.lift) ⟨h.1.2, fun _ x => (h.2 x).ren _⟩).symm

theorem paper_wh_letpair (a : Tm S ε Γ (.prod A B)) (r : Rgn S (B :: A :: Γ) (N ++ L))
    (W : Blocks S Γ L N) (h : IsPaper (.wh N (.letpair a r) W)) :
    RegionEq (.wh N (.letpair a r) W)
      (.letpair a (.wh N r fun _ x => (W x).ren (Ren.wk.comp Ren.wk).lift)) := by
  refine (eta _ _ h).trans ?_
  simp only [lsubst, wk_cfgs, Rgn.ren_ren, ← Ren.lift_comp]
  exact .letpair_congr (.refl _ h.1.1)
    (eta r (fun _ x => (W x).ren (Ren.wk.comp Ren.wk).lift) ⟨h.1.2, fun _ x => (h.2 x).ren _⟩).symm

theorem paper_wh_case (a : Tm S ε Γ (.sum A B)) (r : Rgn S (A :: Γ) (N ++ L))
    (s : Rgn S (B :: Γ) (N ++ L)) (W : Blocks S Γ L N) (h : IsPaper (.wh N (.case a r s) W)) :
    RegionEq (.wh N (.case a r s) W)
      (.case a (.wh N r fun _ x => (W x).ren Ren.wk.lift)
        (.wh N s fun _ x => (W x).ren Ren.wk.lift)) := by
  refine (eta _ _ h).trans ?_
  simp only [lsubst, wk_cfgs]
  exact .case_congr (.refl _ h.1.1)
    (eta r (fun _ x => (W x).ren Ren.wk.lift) ⟨h.1.2.1, fun _ x => (h.2 x).ren _⟩).symm
    (eta s (fun _ x => (W x).ren Ren.wk.lift) ⟨h.1.2.2, fun _ x => (h.2 x).ren _⟩).symm

/-- A substitution undoes a renaming at each target, even under
additional label binders. This invariant avoids assuming closure of
arbitrary paper derivations under label substitution. -/
private def Forwards (ρ : Ren K L) (σ : LSubst S Γ L K) : Prop :=
  ∀ ⦃M : Ctx S⦄ (κ : Ren K M) ⦃A : S.Ty⦄ (x : Var K A),
    RegionEq ((σ (ρ x)).lren κ) (.br (κ x) (.var .z))

private theorem Forwards.wk {ρ : Ren K L} {σ : LSubst S Γ L K} (h : Forwards ρ σ) :
    Forwards ρ (σ.wk (B := B)) := by
  intro M κ A x
  rw [LSubst.wk, ← Rgn.ren_lren]
  exact (h κ x).ren Ren.wk.lift

private theorem Forwards.up {ρ : Ren K L} {σ : LSubst S Γ L K} (h : Forwards ρ σ) (N : Ctx S) :
    Forwards (Ren.appLift N ρ) (σ.up N) := by
  intro M κ A x
  refine Var.appCases N (motive := fun z =>
    RegionEq ((σ.up N (Ren.appLift N ρ z)).lren κ) (.br (κ z) (.var .z))) ?_ ?_ x
  · intro y
    rw [Ren.appLift_appL, LSubst.up, Var.appCases_appL]
    exact .refl _ trivial
  · intro y
    rw [Ren.appLift_appR, LSubst.up, Var.appCases_appR, Rgn.lren_lren]
    exact h ((Ren.appR N).comp κ) y

private theorem cancel (r : Rgn S Γ K) (hr : IsPaper r)
    {ρ : Ren K L} {σ : LSubst S Γ L K} (h : Forwards ρ σ) :
    RegionEq ((r.lren ρ).lsubst σ) r := by
  induction r generalizing L with
  | br x a =>
    have e := h (Ren.id _) x
    rw [Rgn.lren_id] at e
    simpa only [lren, lsubst, subst₁, subst, Ren.id, Tm.subst, Subst.cons, Tm.up_pure] using
      e.subst ((Subst.id _).cons a)
  | let_ _ _ ih => exact .let_congr (.refl _ hr.1) (ih hr.2 h.wk)
  | letpair _ _ ih => exact .letpair_congr (.refl _ hr.1) (ih hr.2 h.wk.wk)
  | case _ _ _ ir is => exact .case_congr (.refl _ hr.1) (ir hr.2.1 h.wk) (is hr.2.2 h.wk)
  | wh N _ _ ir iw =>
    exact .wh_congr (ir hr.1 (h.up N)) fun _ x => iw x (hr.2 x) (h.up N).wk

theorem paper_wh_dead (r : Rgn S Γ L) (W : Blocks S Γ L N) (hr : IsPaper r)
    (hW : ∀ ⦃A : S.Ty⦄ (x : Var N A), IsPaper (W x)) :
    RegionEq (.wh N (r.lren (Ren.appR N)) W) r := by
  refine (eta (r.lren (Ren.appR N)) W ⟨hr.lren _, hW⟩).trans (cancel r hr ?_)
  intro M κ A x
  simp only [cfgs, Rgn.lren, Ren.appR, Ren.appLift_appR]
  exact .step (.cfg_beta₂ _ _ _) ⟨trivial, fun _ y => ((hW y).ren _).lren _⟩ trivial

theorem restrict_paper (r : Rgn S Γ L) (ρ : Ren K L) (h : Targets r ρ) (hr : IsPaper r) :
    IsPaper (restrict r ρ h) := by
  induction r generalizing K with
  | br => trivial
  | let_ _ _ ih | letpair _ _ ih => exact ⟨hr.1, ih ρ h hr.2⟩
  | case _ _ _ ir is => exact ⟨hr.1, ir ρ h.1 hr.2.1, is ρ h.2 hr.2.2⟩
  | wh N _ _ ir iw => exact ⟨ir _ h.1 hr.1, fun _ x => iw x _ (h.2 x) (hr.2 x)⟩

theorem paper_wh_nil (r : Rgn S Γ L) (W : Blocks S Γ L []) (hr : IsPaper r) :
    RegionEq (.wh [] r W) r := by
  have h := paper_wh_dead r W hr (fun _ x => nomatch x)
  change RegionEq (.wh [] (r.lren (Ren.id L)) W) r at h
  rwa [Rgn.lren_id] at h

end SSA.LexicalComparison.Proofs
