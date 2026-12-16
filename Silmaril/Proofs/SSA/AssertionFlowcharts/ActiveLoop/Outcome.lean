module

public import Silmaril.Proofs.SSA.AssertionFlowcharts.ActiveLoop.Cycle

public section

namespace Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Proofs

open _root_.SSA

open Ref Nom SepAlg AssertionCompleteness

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {I : Model N sig W} {Γ : Ctx sig} {P : Assn I Γ}

private theorem outset (γ : I.env Γ) {w} {R : W → Prop} (inv : Stable I R) (hw : R w) :
    I.M.out ((realize I active).den γ) w = I.M.out (⊥ : I.T PUnit) w := by
  have h := unfolds γ
  refine Machine.out_eq_iff'.mpr ⟨iff_of_false (safe h inv hw) I.M.not_faults_bot, fun _ =>
    ⟨fun o => ?_, iff_of_true (diverges h inv hw ((realize I active).supports_den γ)) I.M.diverges_bot⟩⟩
  exact iff_of_false (fun ⟨_, _, _, e, _⟩ => no_exit h e)
    (fun ⟨_, _, _, e, _⟩ => I.M.not_exits_bot e)

theorem plain (hp : P.Entails (ready I Γ)) (L : LTyR I Γ Exit) :
    EqReg L (realize I active) (realize I silent) P := by
  have live γ h (hh : h ∈ P.sat γ) g w (hj : Join h g w) : ∃ R, Stable I R ∧ R w :=
    hp γ hh 1 g w (by rwa [one_smul])
  apply eqReg_iff.mpr
  refine ⟨?_, ?_, ?_⟩
  · intro γ h hh g w hj
    obtain ⟨R, inv, hw⟩ := live γ h hh g w hj
    exact ⟨safe (unfolds γ) inv hw, fun _ _ _ e => (no_exit (unfolds γ) e).elim⟩
  · intro γ
    rw [show (realize I silent).den γ = ⊥ from spin_den γ]
    exact fun _ _ _ _ _ => ⟨I.M.not_faults_bot, fun _ _ _ e => (I.M.not_exits_bot e).elim⟩
  · intro γ h hh g w hj
    obtain ⟨R, inv, hw⟩ := live γ h hh g w hj
    rw [show (realize I silent).den γ = ⊥ from spin_den γ]
    exact outset γ inv hw

theorem tested_eq (hp : P.Entails (ready I Γ)) :
    EqReg (.arr .unit .top .none) (realize I (tested active)) (realize I (tested silent)) P := by
  let t : Tm sig .pure Γ (.sum .unit .unit) := .pop () .unit
  have a := plain (I := I) (P := P.wk.and (.inrTop t))
    (fun δ _ h => hp δ.1 h.1) (.arr .unit .top .none)
  have b : EqReg (I := I) (.arr .unit .top .none) (.app .stoup .unit) (.app .stoup .unit)
      (P.wk.and (.inlTop t)) :=
    jumps_iff.mpr ⟨fun _ _ _ => trivial, fun _ _ => rfl⟩
  exact ⟨(b.1.case a.1).none, (b.2.1.case a.2.1).none, AgreeReg.case (fun _ => rfl) b.2.2 a.2.2⟩


end Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Proofs
