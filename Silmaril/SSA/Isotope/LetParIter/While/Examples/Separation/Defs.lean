module

public import Silmaril.SSA.Isotope.LetParIter.While.Translation.Examples.Thms

/-! # Separate guard visits for the two branches of a fork -/

@[expose] public section

namespace Silmaril.Isotope.LetParIter.While.Counter

open Silmaril.Semantics.While.Syntax

/-- Moving the fork outside the loop duplicates the guard and separates the
two stopping decisions. Compare with `program`. -/
def independent : PCmd Int Unit := .par (.whileDo () (.atom 1)) (.whileDo () (.atom 2))

end Silmaril.Isotope.LetParIter.While.Counter
