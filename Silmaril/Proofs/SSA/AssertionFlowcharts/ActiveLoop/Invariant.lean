module

public import Silmaril.Proofs.SSA.AssertionFlowcharts.ActiveLoop.RulesFix

public section

namespace Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Proofs

open _root_.SSA

open Ref Nom SepAlg AssertionCompleteness

local notation "I" => ActiveLoop.model
local notation "p" => select ActiveLoop.model.M
variable {Γ : Ctx sig} {l k j j' : sig.LTy}

variable {e : EffAlg I}

@[expose] def observes : Judg I e → Prop
  | .eqReg _ r s P => RegionSame r s P
  | .eqLab _ t u M => LabelSame t u M
  | .reg .. | .lab .. => True

private theorem reg_eq {r s : RTm I Γ l .reg} {P : Assn I Γ}
    (h : ∀ γ, r.den γ = s.den γ) : RegionSame r s P :=
  fun γ _ _ _ => by rw [h γ]; exact refl

private theorem lab_eq {t u : RTm I Γ l (.lab k)} {M : LTyR I Γ k}
    (h : ∀ γ, t.den γ = u.den γ) : LabelSame t u M :=
  fun γ _ _ _ _ => by rw [h γ]; exact refl

/-- In this model all control equations preserve the selected
observation. No restriction is placed on intermediate terms. -/
theorem invariant {q : Judg I e} {d : Der (specs I) e q} (h : ControlEq d) : observes q := by
  have sound {q : Judg I e} (d : Der (specs I) e q) : q.Valid :=
    Der.sound equivariant noInvent w1 w2 valid (fun _ _ _ _ h => h.elim) d
  induction h with
  | reflReg => exact fun _ _ _ _ => refl
  | symmReg _ ih => exact fun γ w hp y => symm (ih γ w hp y)
  | transReg _ _ a b => exact fun γ w hp y => trans (a γ w hp y) (b γ w hp y)
  | @conseqEq _ _ _ _ _ _ _ _ h _ ih => exact fun γ w hp => ih γ w (h γ hp)
  | narrowEq _ ih | effEq _ ih => exact ih
  | orEq _ _ a b => exact fun γ w hp => hp.elim (a γ w) (b γ w)
  | exEq _ ih =>
    rintro γ w ⟨x, hp⟩
    have hh := ih (γ, x) w hp
    rwa [RTm.den_wk, RTm.den_wk] at hh
  | botEq => exact fun _ _ hp => hp.elim
  | frameEq _ ih => exact fun γ _ ⟨w, _, hp, _⟩ => ih γ w hp
  | reflLab => exact fun _ _ _ _ _ => refl
  | symmLab _ ih => exact fun γ x w hp y => symm (ih γ x w hp y)
  | transLab _ _ a b => exact fun γ x w hp y => trans (a γ x w hp y) (b γ x w hp y)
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
  | @congSletLab _ _ _ _ _ _ _ _ _ s _ _ ds _ _ a b =>
    intro γ x w hp i
    apply bind (b γ x w hp i)
    intro y n q
    obtain ⟨u, hu⟩ := post (lab_supp s γ x i) ((eqLab_iff.mp (sound ds)).1 γ x) hp q
    exact a γ y u hu n
  | @congApp _ _ _ _ _ _ _ _ v v' _ h _ ih =>
    intro γ w hp
    simp only [RTm.den, ← h γ]
    exact ih γ (model.val v γ) w hp
  | @congLet _ _ _ _ _ v _ _ _ h _ _ ih =>
    intro γ w hp
    simp only [RTm.den, ← h γ]
    exact ih (γ, model.val v γ) w ⟨hp, rfl⟩
  | @congLetpair _ _ _ _ _ _ v _ _ _ h _ _ ih =>
    intro γ w hp
    simp only [RTm.den, ← h γ]
    exact ih ((γ, (model.val v γ).1), (model.val v γ).2) w ⟨hp, rfl⟩
  | @congOp _ _ _ f v v' wit F r r' hv _ _ ih =>
    rintro γ _ ⟨_, b, _, hb, _⟩ i
    simp only [RTm.den, ← hv γ]
    apply bind refl
    intro y n _
    exact ih (γ, y) b ⟨emp, b, trivial, hb, join_comm (join_emp b)⟩ n
  | @congCase _ _ _ _ _ _ v _ _ _ _ _ h _ _ _ _ a b =>
    intro γ w hp
    simp only [RTm.den, ← h γ]
    cases hv : model.val v γ with
    | inl x => exact a (γ, x) w ⟨hp, hv⟩
    | inr x => exact b (γ, x) w ⟨hp, hv⟩
  | @congSletReg _ _ _ _ _ _ _ _ r _ _ dr _ _ a b =>
    intro γ w hp i
    apply bind (b γ w hp i)
    intro y n q
    obtain ⟨u, hu⟩ := post (reg_supp r γ i) ((eqReg_iff.mp (sound dr)).1 γ) hp q
    exact a γ y u hu n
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
  | @zeroEta _ _ _ _ _ _ _ _ u => exact fun γ => (model.val u γ).elim
  | @rewrite _ _ _ _ _ _ _ _ _ _ h =>
    intro γ w hp y
    rw [RTm.den_subst₁, RTm.den_subst₁, h γ ⟨w, hp⟩]
    exact refl
  | fixBeta => exact lab_eq (RTm.den_fix_beta _ _)
  | fixNat => exact lab_eq (RTm.den_fix_nat _ _ _)
  | fixDiag => exact lab_eq (RTm.den_fix_diag _ _)
  | @fixUnique _ _ _ _ _ _ _ _ _ _ _ ρ hρ hwf dt _ _ _ ih =>
    exact unique ρ hρ hwf (ValidLab.typ (sound dt)) ih
  | @fixSim _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ _ _ _ dt _ dh _ _ _ _ ih =>
    exact sim ((typLab_set_iff .one φ).mp (ValidLab.typ (sound dt))) (sound dh) ih

end Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Proofs
