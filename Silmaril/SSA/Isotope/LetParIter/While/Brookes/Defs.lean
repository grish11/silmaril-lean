module

public import Silmaril.SSA.Isotope.LetParIter.While.Equations.Thms
public import Silmaril.Semantics.While.Brookes.Thms
public import Silmaril.Semantics.Brookes.Iteration.Thms
public import Silmaril.Semantics.Brookes.Parallel.Pairing.Defs

/-! # WHILE guard results in the finite Brookes model -/

@[expose] public section

namespace Silmaril.Isotope.LetParIter.While.Brookes

open Silmaril.Semantics.Brookes (Behavior)

/-- Keep every guard word and recode only its terminal Boolean.
False exits on the left. True selects the body on the right. -/
def encodeGuard {Store : Type} (g : Behavior Store Bool) : Behavior Store Test :=
  g.mapResult fun b => if b then .inr () else .inl ()

end Silmaril.Isotope.LetParIter.While.Brookes
