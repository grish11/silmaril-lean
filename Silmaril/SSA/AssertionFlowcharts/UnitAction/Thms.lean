module

public import Silmaril.SSA.AssertionFlowcharts.UnitAction.Model
public import Silmaril.SSA.AssertionFlowcharts.Thms
import Silmaril.Proofs.SSA.AssertionFlowcharts.UnitAction

/-!
# Failure of C3 for a common framed specification
-/

public section

namespace Silmaril.SSA.AssertionFlowcharts.UnitAction

open _root_.SSA Ref AssertionCompleteness

variable (i : World) {Γ : Ctx sig}

theorem tick_typed (P : Assn i.model Γ) :
    Der (specs i.model) i.eff
      (.reg .tot (.arr .unit .top .one) (realize i.model tick) P i.eff.one) :=
  Proofs.typed i P

theorem tick_discard (P : Assn i.model Γ) :
    Repaired (specs i.model) i.eff (.arr .unit .top .one)
      (realize i.model tick) (realize i.model skip) P :=
  Proofs.repaired i P

/-- Valid throughout the class, including every frame. -/
theorem tick_valid : language.Valid i (Γ := []) (l := Exit) () tick skip () :=
  Proofs.agrees i

/-- Changing the effect algebra or the exit contract cannot supply
the missing equation. The precondition must be satisfiable. -/
theorem tick_not_control (e : EffAlg i.model) (L : LTyR i.model Γ Exit)
    {P : Assn i.model Γ} (hp : ∃ γ, (P.sat γ).Nonempty) :
    ¬ ∃ d : Der (specs i.model) e (.eqReg L (realize i.model tick) (realize i.model skip) P),
      ControlEq d :=
  Proofs.separates i e L hp

/-- Even empty inputs and a single unit exit suffice. -/
theorem not_C3At (e : EffAlg i.model) : ¬ language.C3At [] Exit i (specs i.model) e :=
  Proofs.fails i e

theorem not_C3 (e : EffAlg i.model) : ¬ language.C3 i (specs i.model) e :=
  fun h => not_C3At i e (h [] Exit)

end Silmaril.SSA.AssertionFlowcharts.UnitAction
