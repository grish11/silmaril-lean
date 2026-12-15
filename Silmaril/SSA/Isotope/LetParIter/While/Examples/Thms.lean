module

public import Silmaril.SSA.Isotope.LetParIter.While.Thms
public import Silmaril.SSA.Isotope.LetParIter.While.Examples.Defs
import Silmaril.Proofs.SSA.Isotope.LetParIter.While.Counter

/-! # Two rounds of feedback and an infinite variant -/

public section

namespace Silmaril.Isotope.LetParIter.While.Counter

/-- The guard sees 0, 4 and 8. The false visit leaves 9 in the counter. -/
theorem two_forks : (loop test body).run 0 = Part.some ((), 9) :=
  Proofs.two_forks

/-- The same terminating fork on every visit, with no reachable exit. -/
theorem forever (s : Int) : (loop (pure (.inr ())) body).run s = Part.none :=
  true_diverges body s

end Silmaril.Isotope.LetParIter.While.Counter
