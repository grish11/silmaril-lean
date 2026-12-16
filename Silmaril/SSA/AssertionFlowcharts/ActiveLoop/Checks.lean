module

public import Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Thms

/-! Closed tests of the two interpretations of C3. -/

namespace Silmaril.SSA.AssertionFlowcharts.ActiveLoop

open _root_.SSA Ref Nom AssertionCompleteness

example (w : Cell) : model.mach.step ⟨.tick, .unit⟩ w = some {Res.mk ∅ (PUnit.unit, w.flip)} ∧
    w.flip ≠ w := ⟨tick_step w, w.flip_ne⟩

example : Function.Injective model.ofName := fun _ _ h => h

example : ¬ language.C3 changing (specs model) effects := not_C3 effects

example : ¬ partialLanguage.C3 changing.toInterpretation (specs model) effects :=
  partial_not_C3 effects

example : ∀ i, language.Valid i (Γ := []) (l := Exit) () (tested active) (tested silent) () :=
  enabled_valid

example : ∀ i, partialLanguage.Valid i (Γ := []) (l := Exit) () (tested active) (tested silent) () :=
  partial_valid

example : (ready model []).sat .unit = Set.univ :=
  Set.eq_univ_of_forall (fun _ => ready_of_enabled changing.enabled _ trivial)

example : Der (specs model) effects (.reg .part (.arr .unit .top .detNb)
    (realize model (tested (Γ := []) active)) .top Fx.detNb) :=
  (typings (Fx.le_refl _) .top).1

example : Der (specs model) effects (.reg .part (.arr .unit .top .none)
    (realize model (tested (Γ := []) silent)) (ready model []) Fx.none) :=
  (typings (Fx.le_iff.mpr fun π h => (Fx.not_has_none π h).elim) (ready model [])).2

end Silmaril.SSA.AssertionFlowcharts.ActiveLoop
