module

public import Silmaril.Proofs.SSA.AssertionFlowcharts.Divergence.Only
import Silmaril.Proofs.SSA.AssertionFlowcharts.Repair

public section

namespace Silmaril.SSA.AssertionFlowcharts.Divergence.Proofs

open _root_.SSA Ref Nom SepAlg

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} {I : Model N S W} {Γ : Ctx S} {l : S.LTy} {A : S.Ty}
    {sg : Specs I} {e : EffAlg I} {P Q : Assn I Γ} {L : LTyR I Γ l}
    {r s : RTm I Γ l .reg} (sound : ∀ {j : Judg I e}, Der sg e j → j.Valid)

include sound in
theorem criterion (h : Nonreturning sg e r P) : Only r P := by
  obtain ⟨L, ε, d, nb, deny⟩ := h
  exact only (sound d) nb deny

private theorem restrict (h : EqReg L r s P) (hp : Q.Entails P) : EqReg L r s Q :=
  ⟨h.1.conseq hp, h.2.1.conseq hp, h.2.2.conseq hp⟩

private theorem on_input (h : Nonreturning sg e r P) (hp : Q.Entails P) : Nonreturning sg e r Q := by
  obtain ⟨L, ε, d, nb, deny⟩ := h
  exact ⟨L, ε, d.conseq hp, nb, deny⟩

include sound in
theorem certificate_sound (h : Certificate sg e L r s P) : EqReg L r s P := by
  obtain ⟨R, D, cover, ⟨d, _⟩, a, b⟩ := h
  have x : EqReg L r s R := sound d
  have y := equal (criterion sound a) (criterion sound b) L
  exact restrict ⟨x.1.or y.1, x.2.1.or y.2.1, x.2.2.or y.2.2⟩ cover

variable {t u : RTm I Γ (.arr A) .reg} {v : Tm S .pure Γ A}

private theorem on_return (h : ReturnsValue sg e t P v) (hp : Q.Entails P) :
    ReturnsValue sg e t Q v := by
  obtain ⟨F, ε, d, ro, ret⟩ := h
  exact ⟨F, ε, d.conseq hp, ro, ret⟩

include sound in
private theorem incompatible {γ : I.env Γ} {w : W} {R D : Assn I Γ}
    (hr : ReturnsValue sg e t R v) (hd : Nonreturning sg e u D)
    (a : w ∈ R.sat γ) (b : w ∈ D.sat γ) (eq : I.M.out (t.den γ) w = I.M.out (u.den γ) w) : False := by
  obtain ⟨_, _, d, _⟩ := hr
  have nd := (((sound d γ).1.2 w a emp w (join_emp w))).1
  exact nd ((criterion sound hd γ w b emp w (join_emp w)).of_out_eq eq).2.1

include sound in
/-- Validity aligns the two independent covers. The only comparisons
needed in the returning case are those of the two pure values. -/
theorem complete (one : ∀ Δ, e.fx (e.one (Γ := Δ)) = Fx.one)
    (ht : Split sg e t P) (hu : Split sg e u P) :
    Certificate sg e (.arr A .top .one) t u P ↔ EqReg (.arr A .top .one) t u P := by
  refine ⟨certificate_sound sound, fun eq => ?_⟩
  obtain ⟨R, D, v, cover, a, b⟩ := ht
  obtain ⟨R', D', v', cover', a', b'⟩ := hu
  let yes := P.and (R.and R')
  let no := D.and D'
  have split : P.Entails (yes.or no) := by
    intro γ w hw
    have ev := eq.2.2 γ w hw emp w (join_emp w)
    rcases cover γ hw with h | h <;> rcases cover' γ hw with k | k
    · exact .inl ⟨hw, h, k⟩
    · exact (incompatible sound a b' h k ev).elim
    · exact (incompatible sound a' b k h ev.symm).elim
    · exact .inr ⟨h, k⟩
  refine ⟨yes, no, split, ?_, on_input b (fun _ _ h => h.1), on_input b' (fun _ _ h => h.2)⟩
  have x := on_return (Q := yes) a (fun _ _ h => h.2.1)
  have y := on_return (Q := yes) a' (fun _ _ h => h.2.2)
  exact (AssertionFlowcharts.Proofs.complete one sound x y).mpr (restrict eq (fun _ _ h => h.1))

end Silmaril.SSA.AssertionFlowcharts.Divergence.Proofs
