module

import Silmaril.SSA.Isotope.LetParIter.While.Atomic.Thms
import Silmaril.Semantics.While.Quotation.Defs

/-! Exercise the quotation with both backends. -/

namespace Silmaril.Isotope.LetParIter.While.Atomic

open scoped Silmaril.Semantics.While
open Semantics.While.Atomic (Store)

private def program := while%[while rel((· != ·), x, 0) do { x := bin((· - ·), x, 1) }]

example (s : Store String UInt8) :
    ((lower program .nil).2.denote Value (model (act Empty.elim) observe)
      (fun x => x.elim) (fun i => Fin.elim0 i)).run s =
      Part.some ((), Function.update s "x" 0) := by
  rw [lower_correct]
  exact countdown_run "x" s

private def threads := pwhile%[x := x + 1 ∥ x := x + 1]

example (s t : Store String UInt8) :
    (Semantics.While.Atomic.Trace.denotePar Empty.elim threads).completes s t () ↔
      t = Function.update s "x" (s "x" + 2) :=
  Semantics.While.Atomic.Trace.increments_iff "x" s t

end Silmaril.Isotope.LetParIter.While.Atomic
