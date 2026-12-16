module

public import Silmaril.Proofs.SSA.BasePreservation.Tightening.Combine

/-! Remove read-only invariance and effect transfer from typings of embedded
terms when only the assertions and the mode are needed. Extends Neel Krishnaswami's
base derivations and Silmaril's `BaseStructure.Standard.erase_reg`. -/

@[expose] public section

namespace SSA.BasePreservation.Tightening.Proofs
open Ref Nom SSA.Std SepAlg BaseStructure Conservativity.Sequential
open Silmaril.SSA.RestrictiveExits.Sequential

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
  {A B : sig.Ty} {μ : Mode}

variable {E : EffAlg (model N)} {L X : LTyR (model N) Γ l} {M Y : LTyR (model N) Γ k}
  {r : RTm (model N) Γ l .reg} {P Q : Assn (model N) Γ}

private theorem replace_exit (L X : LTyR (model N) Γ l) : SubD X (mix L X) :=
  sub_mix _ _ fun γ x => by rw [mix_at]; exact Set.inter_subset_right

theorem change_reg (d : Core (.reg μ L r P Fx.none)) (a : real r) (hp : Q.Entails P)
    (hx : Admits (specs N) B X r Q) : Core (.reg μ X r Q Fx.none) :=
  .narrowReg (by decide) (both d a B X Q hp fun γ => hx γ ()) (replace_exit L X)

theorem change_lab {t : RTm (model N) Γ l (.lab k)} (d : Core (.lab μ L t M))
    (a : real t) (hp : ∀ γ, Y.at γ ≤ M.at γ) (hx : Admits (specs N) B X t Y) :
    Core (.lab μ X t (Y.set .none)) := by
  have h := On.narrowLab (by decide) (both d a B X Y hx) (replace_exit L X)
  apply On.subLab (by decide) h (sub _ _ ?_)
  intro γ x
  rw [mix_at]
  exact fun _ hy => ⟨hp γ x hy, hy⟩

private def Normal : Judg (model N) E → Prop
  | .reg m L r P _ => real r → Core (.reg m (L.seq .none) r P Fx.none)
  | .lab m L t M => real t → Core (.lab m (L.seq .none) t (M.seq .none))
  | .eqReg .. | .eqLab .. => True

private theorem both_none (φ : Fx) : φ.both .none = .none := by
  simp only [Fx.both, Fx.none, and_false]

/-- The original derivation supplies the backward check at the invariant exit.
The recursive call only has to supply a typing in the original mode. -/
private theorem invariant {ε : E.E Γ} (d : Der (specs N) E (.reg μ L r P ε))
    (ho : E.pred .ro ε) (G F : Assn (model N) Γ) (δ : E.E Γ)
    (h : Normal (.reg μ L r P ε)) :
    Normal (E := E) (.reg μ (((L.and G).star F).seq (E.fx δ)) r ((P.and G).star F) (E.seq ε δ)) := by
  intro a
  obtain ⟨u, rfl⟩ := embedded r a
  let X := (((L.and G).star F).seq (E.fx δ)).seq .none
  obtain ⟨B, hb⟩ := admits (show Typed (specs N) E μ _ u _ from ⟨_, .roInv d ho G F δ⟩)
  have ha : Admits (specs N) B X (embed (model N) u) ((P.and G).star F) := by
    intro γ
    have he : X.at γ = (((L.and G).star F).seq (E.fx δ)).at γ :=
      funext (LTyR.at_seq _ _ γ)
    rw [he]
    exact hb γ
  apply change_reg (.frameReg (by decide) (h a) F) a _ ha
  rintro γ w ⟨v, f, hv, hf, j⟩
  exact ⟨v, f, hv.1, hf, j⟩

private theorem normalize {j : Judg (model N) E} (d : Der (specs N) E j) : Normal j := by
  induction d with
  | roInv d ho G F δ ih => exact invariant d ho G F δ ih
  | eqEffectReg _ _ _ ih _ _ => exact ih
  | eqEffectLab _ he _ _ ih _ _ => simpa only [Normal, Standard.seq_none, he] using ih
  | thenReg _ _ ih | thenLab _ _ ih => simpa only [Normal, LTyR.seq_seq, both_none] using ih
  | subEffectReg _ _ ih => exact ih
  | subLab _ he ih => exact fun a => .subLab (by decide) (ih a) (he.seq_mono .none)
  | narrowLab _ he ih => exact fun a => .narrowLab (by decide) (ih a) (he.seq_mono .none)
  | narrowReg _ he ih => exact fun a => .narrowReg (by decide) (ih a) (he.seq_mono .none)
  | stoup => exact fun _ => .stoup (by decide)
  | top => exact fun _ => .top (by decide)
  | fst _ ih => exact fun a => .fst (by decide) (ih a)
  | snd _ ih => exact fun a => .snd (by decide) (ih a)
  | pair _ _ ih ik => exact fun a => .pair (by decide) (ih a.1) (ik a.2)
  | fix _ _ ih ik => exact fun a => .fix (by decide) (ih a.1) (ik a.2)
  | sletLab _ _ ih ik => exact fun a => .sletLab (by decide) (ih a.1) (ik a.2)
  | sletReg _ _ ih ik => exact fun a => .sletReg (by decide) (ih a.1) (ik a.2)
  | fixTotal ρ hρ wf _ _ ih ik =>
    simp only [Normal, LTyR.seq_prod, ← LTyR.seq_wk, LTyR.lower_seq] at ik
    simp only [Normal, LTyR.ex_seq]
    exact fun a => .fixTotal (by decide) ρ hρ wf (ih a.1) (ik (real_wk a.2))
  | lam _ ih =>
    simp only [Normal, ← LTyR.seq_wk] at ih
    simp only [Normal, LTyR.seq, both_none]
    exact fun a => .lam (by decide) (ih a)
  | app _ v _ ih => exact fun a => .app (by decide) (ih a) v (Fx.le_none _)
  | meet _ _ ih ik =>
    simp only [Normal, LTyR.meet_seq]
    exact fun a => .meet (by decide) (ih a) (ik a)
  | exLab _ ih =>
    simp only [Normal, ← LTyR.seq_wk] at ih
    simp only [Normal, LTyR.ex_seq]
    exact fun a => .exLab (by decide) (ih (real_wk a))
  | exReg _ ih =>
    simp only [Normal, ← LTyR.seq_wk] at ih
    exact fun a => .exReg (by decide) (ih (real_wk a))
  | frameReg _ F ih =>
    simp only [Normal, ← LTyR.seq_star]
    exact fun a => .frameReg (by decide) (ih a) F
  | frameLab _ F ih =>
    simp only [Normal, ← LTyR.seq_star]
    exact fun a => .frameLab (by decide) (ih a) F
  | op v e _ ih =>
    simp only [Normal, ← LTyR.seq_wk] at ih
    exact fun a => drop (.op (𝓔 := HeapTypicality.effects N) (ε := Fx.none) (by decide) v e (ih a))
  | opFresh v e hf _ ih =>
    simp only [Normal, ← LTyR.seq_wk] at ih
    exact fun a => drop (.opFresh (𝓔 := HeapTypicality.effects N) (ε := Fx.none) (by decide) v e hf (ih a))
  | let_ _ ih =>
    simp only [Normal, ← LTyR.seq_wk] at ih
    exact fun a => .let_ (by decide) (ih a)
  | letpair _ ih =>
    simp only [Normal, ← LTyR.seq_wk] at ih
    exact fun a => .letpair (by decide) (ih a)
  | case _ _ ih ik =>
    simp only [Normal, ← LTyR.seq_wk] at ih ik
    exact fun a => drop (.case (𝓔 := HeapTypicality.effects N) (ε := Fx.none) (ε' := Fx.none) (by decide) (ih a.1) (ik a.2))
  | abort v => exact fun _ => drop (.abort (by decide) v)
  | bot => exact fun _ => drop (.bot (by decide))
  | conseq _ h ih => exact fun a => .conseq (by decide) (ih a) h
  | or _ _ ih ik => exact fun a => .or (by decide) (ih a) (ik a)
  | forgetLab _ ih => exact fun a => .forgetLab (by decide) (ih a)
  | forgetReg _ ih => exact fun a => .forgetReg (by decide) (ih a)
  | _ => first | exact trivial | exact fun a => False.elim a

variable {u : Reg sig Γ l} {t : Lbl sig Γ l k} {ε : E.E Γ}

theorem regular_reg (d : Der (specs N) E (.reg μ L (embed (model N) u) P ε)) :
    Core (.reg μ L (embed (model N) u) P Fx.none) :=
  .narrowReg (by decide) (normalize d (real_embed u)) (SubD.seq L .none)

theorem regular_lab (d : Der (specs N) E (.lab μ L (embed (model N) t) M)) :
    Core (.lab μ L (embed (model N) t) (M.set .none)) := by
  rw [← Standard.seq_none]
  exact .narrowLab (by decide) (normalize d (real_embed t)) (SubD.seq L .none)

end SSA.BasePreservation.Tightening.Proofs
