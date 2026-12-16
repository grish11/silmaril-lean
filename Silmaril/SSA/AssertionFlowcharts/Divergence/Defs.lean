module

public import Silmaril.SSA.AssertionFlowcharts.Defs

/-!
# A typing criterion for divergence in Neel Krishnaswami's calculus

The new certificate combines the pinned discard repair with a rule
for nonreturning regions. Its premises require ordinary derivations.
It is separate from `SSA.Ref.Der`.
-/

@[expose] public section

namespace Silmaril.SSA.AssertionFlowcharts.Divergence

open _root_.SSA Ref Nom SepAlg

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} {I : Model N S W} {Γ : Ctx S} {l : S.LTy} {A : S.Ty}

/-- The only outcome in every frame is divergence. -/
def Only (r : RTm I Γ l .reg) (P : Assn I Γ) : Prop :=
  ∀ γ h, h ∈ P.sat γ → ∀ g w, Join h g w → I.M.DivOnly (r.den γ) w

/-- A partial typing with a nonblocking effect and an impossible exit.
There is no condition on the effects of individual instructions. -/
def Nonreturning (sg : Specs I) (e : EffAlg I) (r : RTm I Γ l .reg) (P : Assn I Γ) : Prop :=
  ∃ (L : LTyR I Γ l) (ε : e.E Γ),
    Der sg e (.reg .part L r P ε) ∧ e.pred .nb ε ∧ ∀ γ y, L.at γ y = ∅

/-- Classify one region by two typings on a cover of the input. On
the returning part it is total and read-only with a pure result.
On the other part it may have arbitrary state-changing effects. -/
def Split (sg : Specs I) (e : EffAlg I) (r : RTm I Γ (.arr A) .reg) (P : Assn I Γ) : Prop :=
  ∃ (R D : Assn I Γ) (v : Tm S .pure Γ A), P.Entails (R.or D) ∧
    ReturnsValue sg e r R v ∧ Nonreturning sg e r D

/-- A finite proof by cases. On one part use only control and discard.
On the other, supply a nonreturning typing for each side separately. -/
def Certificate (sg : Specs I) (e : EffAlg I) (L : LTyR I Γ l)
    (r s : RTm I Γ l .reg) (P : Assn I Γ) : Prop :=
  ∃ R D : Assn I Γ, P.Entails (R.or D) ∧ Repaired sg e L r s R ∧
    Nonreturning sg e r D ∧ Nonreturning sg e s D

end Silmaril.SSA.AssertionFlowcharts.Divergence
