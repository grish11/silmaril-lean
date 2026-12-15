module

public import Silmaril.SSA.Isotope.LetParIter.While.Thms
public import Silmaril.SSA.Isotope.LetParIter.While.Examples.Defs

public section

namespace Silmaril.Isotope.LetParIter.While.Counter.Proofs

theorem two_forks : (loop test body).run 0 = Part.some ((), 9) := by
  have hb (s : Int) : body.run s = pure ((), s + 3) := by
    simp only [body, fork, StateT.run_bind, StateT.run_pure]
    simp only [StateT.run, snapshot, add, pure_bind]
    rw [show s + 1 + (s + 2) - s = s + 3 by omega]
  have hg (s : Int) : test.run s = pure (if s < 8 then .inr () else .inl (), s + 1) := rfl
  have go (s : Int) : (loop test body).run s =
      if s < 8 then (loop test body).run (s + 4) else Part.some ((), s + 1) := by
    conv_lhs => rw [loop_unfold]
    by_cases h : s < 8 <;>
      simp only [branch, seq, StateT.run_bind, hg, h, ↓reduceIte, pure_bind,
        Sum.elim_inl, Sum.elim_inr, hb, StateT.run_pure]
    · rw [show s + 1 + 3 = s + 4 by omega]
    · rfl
  rw [go 0]
  simp
  rw [go 4]
  simp
  rw [go 8]
  simp

end Silmaril.Isotope.LetParIter.While.Counter.Proofs
