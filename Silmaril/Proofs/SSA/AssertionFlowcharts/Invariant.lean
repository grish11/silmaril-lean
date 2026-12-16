module

public import Silmaril.Proofs.SSA.AssertionFlowcharts.RulesFix

public section

namespace Silmaril.SSA.AssertionFlowcharts.Proofs

open _root_.SSA Ref AssertionCompleteness

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Model N S W} {Γ : Ctx S} {l k : S.LTy}

theorem op_ne_ret (f : S.EOp) (v : Tm S .pure Γ (S.esrc f))
    (r : RTm I (S.etrg f :: Γ) l .reg) (γ : I.env Γ) (y : I.lab l) :
    (RTm.op f v r).den γ ≠ Tree.ret y := by
  intro h
  obtain ⟨_, he, _⟩ := (bind_returns ..).mp h
  exact Tree.ret_ne_node _ _ _ he.symm

private theorem reg_eq {r s : RTm I Γ l .reg} {P : Assn I Γ}
    (h : ∀ γ, r.den γ = s.den γ) : RegionReturn r s P :=
  fun γ _ _ _ => by rw [h γ]

private theorem lab_eq {t u : RTm I Γ l (.lab k)} {M : LTyR I Γ k}
    (h : ∀ γ, t.den γ = u.den γ) : LabelReturn t u M :=
  fun γ _ _ _ _ => by rw [h γ]

variable {sg : Specs I} {e : EffAlg I}

/-- Only the ordinary safety consequences of typing are needed.
Apply this lemma with the port's soundness theorem. -/
theorem preserves (sound : ∀ {j : Judg I e}, Der sg e j → j.Valid)
    {j : Judg I e} {d : Der sg e j} (h : ControlEq d) : PreservesReturn j := by
  induction h with
  | reflReg => exact fun _ _ _ _ => Iff.rfl
  | symmReg _ ih => exact fun γ w hp y => (ih γ w hp y).symm
  | transReg _ _ a b => exact fun γ w hp y => (a γ w hp y).trans (b γ w hp y)
  | @conseqEq _ _ _ _ _ _ _ _ h _ ih => exact fun γ w hp => ih γ w (h γ hp)
  | narrowEq _ ih | effEq _ ih => exact ih
  | orEq _ _ a b => exact fun γ w hp => hp.elim (a γ w) (b γ w)
  | exEq _ ih =>
    rintro γ w ⟨x, hp⟩
    simpa only [RTm.den_wk] using ih (γ, x) w hp
  | botEq => exact fun _ _ hp => hp.elim
  | frameEq _ ih => exact fun γ _ ⟨w, _, hp, _⟩ => ih γ w hp
  | reflLab => exact fun _ _ _ _ _ => Iff.rfl
  | symmLab _ ih => exact fun γ x w hp y => (ih γ x w hp y).symm
  | transLab _ _ a b => exact fun γ x w hp y => (a γ x w hp y).trans (b γ x w hp y)
  | @subEq _ _ _ _ _ _ _ _ _ h _ ih => exact fun γ x w hp => ih γ x w (h.sound.1 γ x hp)
  | narrowEqLab _ ih => exact ih
  | frameEqLab _ ih =>
    intro γ x w hp
    rw [LTyR.at_star] at hp
    obtain ⟨a, _, ha, _⟩ := hp
    exact ih γ x a ha
  | @effEqLab _ _ _ _ _ _ _ _ _ _ _ h _ ih =>
    intro γ x w hp
    rw [← LTyR.at_eq_of_set_eq h] at hp
    exact ih γ x w hp
  | congFst _ ih => exact fun γ x w hp => ih γ (.inl x) w hp
  | congSnd _ ih => exact fun γ x w hp => ih γ (.inr x) w hp
  | congPair _ _ a b =>
    rintro γ (x | x) w hp
    · exact a γ x w hp
    · exact b γ x w hp
  | congLam _ ih => exact fun γ x w hp => ih (γ, x) w hp
  | @congFix _ _ _ _ _ _ _ _ _ _ _ _ dt _ _ a b =>
    exact cong_fix (eqLab_iff.mp (sound dt)).1 a b
  | @congSletLab _ _ _ _ _ _ _ _ _ _ _ _ ds _ _ a b =>
    intro γ x w hp
    exact same_bind (b γ x w hp) (fun y hy => a γ y w
      (ret_post ((eqLab_iff.mp (sound ds)).1 γ x) hp hy))
  | @congApp _ _ _ _ _ _ _ _ v v' _ h _ ih =>
    intro γ w hp
    simp only [RTm.den, ← h γ]
    exact ih γ (I.val v γ) w hp
  | @congLet _ _ _ _ _ v _ _ _ h _ _ ih =>
    intro γ w hp
    simp only [RTm.den, ← h γ]
    exact ih (γ, I.val v γ) w ⟨hp, rfl⟩
  | @congLetpair _ _ _ _ _ _ v _ _ _ h _ _ ih =>
    intro γ w hp
    simp only [RTm.den, ← h γ]
    exact ih ((γ, (I.val v γ).1), (I.val v γ).2) w ⟨hp, rfl⟩
  | congOp => exact fun γ _ _ y => iff_of_false (op_ne_ret _ _ _ γ y) (op_ne_ret _ _ _ γ y)
  | @congCase _ _ _ _ _ _ v _ _ _ _ _ h _ _ _ _ a b =>
    intro γ w hp
    simp only [RTm.den, ← h γ]
    cases hv : I.val v γ with
    | inl x => exact a (γ, x) w ⟨hp, hv⟩
    | inr x => exact b (γ, x) w ⟨hp, hv⟩
  | @congSletReg _ _ _ _ _ _ _ _ _ _ _ dr _ _ a b =>
    intro γ w hp
    exact same_bind (b γ w hp) (fun y hy => a γ y w
      (ret_post ((eqReg_iff.mp (sound dr)).1 γ) hp hy))
  | andBeta1 => exact lab_eq (RTm.den_fst_pair _ _)
  | andBeta2 => exact lab_eq (RTm.den_snd_pair _ _)
  | andEta => exact lab_eq (RTm.den_pair_eta _)
  | topEta => exact lab_eq (RTm.den_top_eta _ _)
  | arrEta => exact lab_eq (RTm.den_lam_eta _)
  | stoupBetaLab => exact lab_eq (RTm.den_slet_beta _ _)
  | arrBeta => exact reg_eq (RTm.den_app_lam _ _)
  | letBeta => exact reg_eq (RTm.den_let_beta _ _)
  | prodBeta => exact reg_eq (RTm.den_pair_beta _ _ _)
  | prodEta => exact reg_eq (RTm.den_letpair_eta _ _)
  | sumBetaL => exact reg_eq (RTm.den_case_inl _ _ _)
  | sumBetaR => exact reg_eq (RTm.den_case_inr _ _ _)
  | sumEta => exact reg_eq (RTm.den_case_eta _ _)
  | stoupBetaReg => exact reg_eq (RTm.den_slet_beta _ _)
  | @zeroEta _ _ _ _ _ _ _ _ u => exact fun γ => (I.val u γ).elim
  | @rewrite _ _ _ _ _ _ _ _ _ _ h =>
    intro γ w hp y
    rw [RTm.den_subst₁, RTm.den_subst₁, h γ ⟨w, hp⟩]
  | fixBeta => exact lab_eq (RTm.den_fix_beta _ _)
  | fixNat => exact lab_eq (RTm.den_fix_nat _ _ _)
  | fixDiag => exact lab_eq (RTm.den_fix_diag _ _)
  | @fixUnique _ _ _ _ _ _ _ _ _ _ _ ρ hρ hwf dt _ _ _ ih =>
    exact unique ρ hρ hwf (ValidLab.typ (sound dt)) ih
  | @fixSim _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ _ _ _ dt _ _ _ _ _ _ ih =>
    exact sim ((typLab_set_iff .one φ).mp (ValidLab.typ (sound dt))) ih

end Silmaril.SSA.AssertionFlowcharts.Proofs
