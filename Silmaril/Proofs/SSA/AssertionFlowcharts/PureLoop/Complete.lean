module

public import Silmaril.Proofs.SSA.AssertionFlowcharts.PureLoop.Simulation
public import Silmaril.Proofs.SSA.AssertionFlowcharts.PureLoop.Unique

public section

namespace Silmaril.SSA.AssertionFlowcharts.PureLoop.Proofs

open _root_.SSA Ref Nom AssertionCompleteness

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Model N S W} {Γ : Ctx S} {A B : S.Ty}
    {sg : Specs I} {e : EffAlg I} {l : S.LTy}

variable {C : S.Ty} {v : Transition Γ A B} {u : Transition Γ C B}
    {x : Tm S .pure Γ A} {z : Tm S .pure Γ C} {P : Assn I Γ}

private theorem weaken {γ : I.env Γ} {y : I.ty B} {a : I.ty A} (h : Ends I v γ y a) :
    Ends I (v.ren (Ren.wk (A := B)).lift) (γ, y) y a := by
  induction h with
  | exit h => exact .exit (by rwa [I.val_ren, I.renEnv_lift, I.renEnv_wk])
  | step h _ ih => exact .step (by rwa [I.val_ren, I.renEnv_lift, I.renEnv_wk]) ih

private theorem saved (hj : PureJoin I e) (Q : Assn I (B :: Γ))
    (hq : ∀ γ y w, w ∈ Q.sat (γ, y) → Ends I v γ y (I.val x γ)) :
    Control sg e (dest I Γ B).wk (realize I (run v x)).wk (.app .stoup (.var .z)) Q := by
  apply terminating hj (v.ren Ren.wk.lift) (x.ren Ren.wk)
  rintro ⟨γ, y⟩ w hw
  rw [I.val_ren, I.renEnv_wk]
  exact weaken (hq γ y w hw)

theorem derive (hj : PureJoin I e)
    (eq : ∀ γ, (P.sat γ).Nonempty → ∀ y, Ends I v γ y (I.val x γ) ↔ Ends I u γ y (I.val z γ)) :
    Control sg e (dest I Γ B) (realize I (run v x)) (realize I (run u z)) P := by
  let Y : Assn I (B :: Γ) := .pure (fun δ => Ends I v δ.1 δ.2 (I.val x δ.1)) (by
    rintro π ⟨γ, y⟩ h
    change Ends I v (π • γ) (π • y) (I.val x (π • γ))
    rw [I.val_smul]
    exact smul_path π h)
  let Q := P.wk.and Y
  let R := P.and (neg Y.ex)
  let r := realize I (run v x)
  let s := realize I (run u z)
  let L := dest I Γ B
  have onExit : Control sg e L r s Q.ex := by
    have a := saved (sg := sg) (v := v) (x := x) hj Q (fun _ _ _ h => h.2)
    have b := saved (sg := sg) (v := u) (x := z) hj Q
      (fun γ y w h => (eq γ ⟨w, h.1⟩ y).mp h.2)
    obtain ⟨_, he⟩ := chain a (rev b)
    exact ⟨_, he.exEq (L := L) (r := r) (r' := s)⟩
  have onLoop : Control sg e L r s R := by
    have a := divergent (sg := sg) hj v x R (fun _ _ h => h.2)
    have b := divergent (sg := sg) hj u z R
      (fun γ w h ⟨y, p⟩ => h.2 ⟨y, (eq γ ⟨w, h.1⟩ y).mpr p⟩)
    exact chain a (rev b)
  obtain ⟨_, ha⟩ := onExit
  obtain ⟨_, hb⟩ := onLoop
  have cover : P.Entails (Q.ex.or R) := by
    intro γ w hw
    by_cases h : ∃ y, Ends I v γ y (I.val x γ)
    · obtain ⟨y, hh⟩ := h
      exact .inl ⟨y, hw, hh⟩
    · exact .inr ⟨hw, h⟩
  exact ⟨_, (ha.orEq hb).conseqEq (h2 := cover)⟩

theorem complete (hj : PureJoin I e) {φ : Fx}
    (h : EqReg (.arr B .top φ) (realize I (run v x)) (realize I (run u z)) P) :
    Control sg e (.arr B .top φ) (realize I (run v x)) (realize I (run u z)) P := by
  obtain ⟨d, he⟩ := derive (sg := sg) hj (v := v) (x := x) (u := u) (z := z) (P := P)
    (fun _ hp _ => ⟨reflects h.2.2 hp, reflects h.2.2.symm hp⟩)
  exact ⟨_, he.effEq (d1 := d) (L' := .arr B .top φ) (h2 := rfl)⟩

end Silmaril.SSA.AssertionFlowcharts.PureLoop.Proofs
