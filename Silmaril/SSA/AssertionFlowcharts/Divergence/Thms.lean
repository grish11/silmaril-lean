module

public import Silmaril.SSA.AssertionFlowcharts.Divergence.Defs
import Silmaril.Proofs.SSA.AssertionFlowcharts.Divergence.Complete

/-!
# A sound typing rule for replacing nonreturning code

New results for Neel Krishnaswami's sequential outcome semantics.
-/

public section

namespace Silmaril.SSA.AssertionFlowcharts.Divergence

open _root_.SSA Ref Nom

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} {I : Model N S W} {Γ : Ctx S} {l : S.LTy} {r s : RTm I Γ l .reg}
    {P : Assn I Γ} {L : LTyR I Γ l} {φ : Fx} {sg : Specs I} {e : EffAlg I}

/-- This characterization concerns semantic typing. It makes no
completeness assumption about syntactic typing. -/
theorem valid_iff (nb : φ.nb) (deny : ∀ γ y, L.at γ y = ∅) :
    ValidReg .part L r P φ ↔ Only r P :=
  ⟨fun h => Proofs.only h nb deny, fun h => Proofs.typed h L φ⟩

/-- Every partial-correctness effect predicate holds when the only
outcome is divergence, even for actions changing the state. -/
theorem Only.typed (h : Only r P) (L : LTyR I Γ l) (φ : Fx) : ValidReg .part L r P φ :=
  Proofs.typed h L φ

theorem Only.eq_iff (h : Only r P) (L : LTyR I Γ l) : EqReg L r s P ↔ Only s P :=
  ⟨Proofs.reflects h, fun k => Proofs.equal h k L⟩

/-- The new rule alone, without a returning case or any equation
between the two terms as a premise. -/
theorem Certificate.nonreturning (h : Nonreturning sg e r P) (k : Nonreturning sg e s P)
    (L : LTyR I Γ l) : Certificate sg e L r s P :=
  ⟨.bot, P, fun _ _ hw => .inr hw, ⟨_, .control .botEq⟩, h, k⟩

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 N W) (hW2 : NomSepAlg.W2 N W)
    (hsp : ∀ f, (sg.sp f).Valid (sg.fresh f))
    (hax : ∀ {Δ : Ctx S} {k : S.LTy} (K : LTyR I Δ k) (t u : RTm I Δ k .reg) (Q : Assn I Δ),
      sg.ax K t u Q → EqReg K t u Q)

include hE hI hW1 hW2 hsp hax

/-- Use the hypotheses of the port's soundness theorem. -/
theorem Nonreturning.only (h : Nonreturning sg e r P) : Only r P :=
  Proofs.criterion (Der.sound hE hI hW1 hW2 hsp hax) h

/-- Sound for arbitrary label records, regions and control graphs. -/
theorem Certificate.sound (h : Certificate sg e L r s P) : EqReg L r s P :=
  Proofs.certificate_sound (Der.sound hE hI hW1 hW2 hsp hax) h

/-- Relative completeness. Each side comes with its own two
typings and cover. Agreement of the covers is derived. -/
theorem complete {A : S.Ty} {t u : RTm I Γ (.arr A) .reg}
    (one : ∀ Δ, e.fx (e.one (Γ := Δ)) = Fx.one) (ht : Split sg e t P) (hu : Split sg e u P) :
    Certificate sg e (.arr A .top .one) t u P ↔ EqReg (.arr A .top .one) t u P :=
  Proofs.complete (Der.sound hE hI hW1 hW2 hsp hax) one ht hu

end Silmaril.SSA.AssertionFlowcharts.Divergence
