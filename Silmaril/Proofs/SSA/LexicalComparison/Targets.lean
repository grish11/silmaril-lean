module

public import Silmaril.SSA.LexicalComparison.Targets.Defs

public section

namespace SSA.LexicalComparison.Proofs

variable {S : Sig} {Γ K L N : Ctx S}

theorem targets_lren (r : Rgn S Γ K) (ρ : Ren K L) : Targets (r.lren ρ) ρ := by
  induction r generalizing L with
  | br x _ => exact ⟨x, rfl⟩
  | let_ _ _ ih | letpair _ _ ih => exact ih ρ
  | case _ _ _ ir is => exact ⟨ir ρ, is ρ⟩
  | wh N _ _ ir iw => exact ⟨ir (Ren.appLift N ρ), fun _ x => iw x (Ren.appLift N ρ)⟩

theorem lren_restrict (r : Rgn S Γ L) (ρ : Ren K L) (h : Targets r ρ) :
    (restrict r ρ h).lren ρ = r := by
  induction r generalizing K with
  | br x a => exact congrArg (fun y => Rgn.br y a) (Classical.choose_spec h)
  | let_ a _ ih => exact congrArg (Rgn.let_ a) (ih ρ h)
  | letpair a _ ih => exact congrArg (Rgn.letpair a) (ih ρ h)
  | case e _ _ ir is => exact congr (congrArg (Rgn.case e) (ir ρ h.1)) (is ρ h.2)
  | wh N _ _ ir iw =>
    exact congr (congrArg (Rgn.wh N) (ir _ h.1)) (funext fun _ => funext fun x => iw x _ (h.2 x))

private theorem disjoint {A : S.Ty} (x : Var N A) (y : Var L A) :
    x.appL ≠ Var.appR N y := by
  intro h
  have e := congrArg (Var.appCases N (motive := fun _ => Bool)
    (fun _ => true) (fun _ => false)) h
  rw [Var.appCases_appL, Var.appCases_appR] at e
  cases e

theorem targets_br_iff {A : S.Ty} (x : Var (N ++ L) A) (a : Tm S .pure Γ A) :
    Targets (.br x a) (Ren.appR N) ↔ ∀ y : Var N A, x ≠ y.appL := by
  constructor
  · rintro ⟨z, rfl⟩ y
    exact Ne.symm (disjoint y z)
  · refine Var.appCases N (motive := fun z =>
      (∀ y : Var N A, z ≠ y.appL) → Targets (.br z a) (Ren.appR N)) ?_ ?_ x
    · exact fun y h => (h y rfl).elim
    · exact fun z _ => ⟨z, rfl⟩

theorem whFix_restrict (W : Blocks S Γ L N)
    (h : ∀ ⦃A : S.Ty⦄ (x : Var N A), Targets (W x) (Ren.appR N)) :
    LEqv (LTm.whFix N fun _ x => (W x).tr)
      (LTm.rcd N fun _ x => .lam (restrict (W x) (Ren.appR N) (h x)).tr) := by
  refine (LEqv.whFix_congr ?_).trans
    (LEqv.whFix_nr fun _ x => (restrict (W x) (Ren.appR N) (h x)).tr)
  intro A x
  have e := Rgn.tr_lren (restrict (W x) (Ren.appR N) (h x)) (Ren.appR N)
  rw [lren_restrict] at e
  exact e

theorem wh_dc1_restrict (r : Rgn S Γ (N ++ (K ++ L)))
    (W : ∀ ⦃A : S.Ty⦄, Var K A → Rgn S (A :: Γ) (N ++ (K ++ L)))
    (V : Blocks S Γ (K ++ L) N)
    (hr : Targets r (Ren.appR N))
    (hW : ∀ ⦃A : S.Ty⦄ (x : Var K A), Targets (W x) (Ren.appR N)) :
    Rgn.Eqv (.wh (N ++ K) (r.lren (Ren.assocInv N)) (Rgn.catBlocks W V))
      (.wh K (restrict r (Ren.appR N) hr) fun _ x => restrict (W x) (Ren.appR N) (hW x)) := by
  have e := Rgn.wh_dc1 (restrict r (Ren.appR N) hr)
    (fun _ x => restrict (W x) (Ren.appR N) (hW x)) V
  simpa only [lren_restrict] using e

end SSA.LexicalComparison.Proofs
