module

public import Silmaril.Proofs.SSA.AssertionFlowcharts.Nested.Complete
import Silmaril.Proofs.SSA.AssertionFlowcharts.Partial.Valid

public section

namespace Silmaril.SSA.AssertionFlowcharts.Nested.Proofs

open _root_.SSA Ref Nom
open AssertionCompleteness (realize ControlEq)
open PureLoop (Control)
open Partial (Leaf)

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} {I : Model N S W} {Γ Δ : Ctx S} {l k j : S.LTy} {p : S.CTy} {A B : S.Ty}
    {sg : Specs I} {e : EffAlg I}

open AssertionCompleteness.Pointers (unrestricted)

variable {r s : RTm I Γ l .reg} {P : Assn I Γ}

private theorem safe (hr : Pure r) : TypReg (unrestricted I Γ l) r P := by
  intro γ
  rcases leaves hr γ with h | ⟨y, h⟩
  · rw [h]
    exact fun _ _ _ _ _ => ⟨I.M.not_faults_bot, fun _ _ _ ex => (I.M.not_exits_bot ex).elim⟩
  · rw [h]
    refine Machine.Triple.ret (LTyR.supports_post _ γ) (fun w _ => ?_)
    change w ∈ (unrestricted I Γ l).at γ y
    simpa only [free, LTyR.at_set] using any γ y w

theorem valid_iff (hr : Pure r) (hs : Pure s) :
    EqReg (unrestricted I Γ l) r s P ↔ ∀ γ, (P.sat γ).Nonempty → r.den γ = s.den γ := by
  constructor
  · intro h γ ⟨w, hw⟩
    exact Partial.Proofs.same I w (leaves hr γ) (leaves hs γ)
      (h.2.2 γ w hw SepAlg.emp w (SepAlg.join_emp w))
  · intro h
    exact eqReg_iff.mpr ⟨safe hr, safe hs, fun γ w hw _ _ _ => by rw [h γ ⟨w, hw⟩]⟩

/-- Reachable silence suffices, even if the original syntax contains
instructions of arbitrary arity in unreachable code. -/
theorem silent_complete (E : PureEffects e) {a b : Reg S Γ l}
    (h : EqReg (unrestricted I Γ l) (realize I a) (realize I b) P)
    (ha : ∀ γ, (P.sat γ).Nonempty → Leaf ((realize I a).den γ))
    (hb : ∀ γ, (P.sat γ).Nonempty → Leaf ((realize I b).den γ)) :
    Control sg e (unrestricted I Γ l) (realize I a) (realize I b) P := by
  apply (Partial.control_iff sg e h ha hb).mpr
  apply derive E (realize_pure _ (Partial.cut_pure a)) (realize_pure _ (Partial.cut_pure b))
  intro γ hp
  rw [Partial.cut_eq I (ha γ hp), Partial.cut_eq I (hb γ hp)]
  obtain ⟨w, hw⟩ := hp
  exact Partial.Proofs.same I w (ha γ ⟨w, hw⟩) (hb γ ⟨w, hw⟩)
    (h.2.2 γ w hw SepAlg.emp w (SepAlg.join_emp w))

end Silmaril.SSA.AssertionFlowcharts.Nested.Proofs
