module

public import Silmaril.SSA.Isotope.LetParIter.While.Translation.Thms
public import Silmaril.SSA.Isotope.LetParIter.While.Examples.Thms

/-! # Executing a closed LetParIter translation of a parallel WHILE loop -/

@[expose] public section

namespace Silmaril.Isotope.LetParIter.While.Counter

open Silmaril.Semantics.While.Syntax

def program : PCmd Int Unit := .whileDo () (.par (.atom 1) (.atom 2))

noncomputable def run (g : M Test) (s : Int) : Part (Unit × Int) :=
  ((lowerPar program .nil).2.denote Value (model add (fun _ => g)) snapshot
    (iterControl Value M) (fun x => x.elim) (fun i => Fin.elim0 i)).run s

theorem compiled_two_forks : run test 0 = Part.some ((), 9) := by
  rw [run, lowerPar_correct]
  exact two_forks

theorem compiled_forever (s : Int) : run (pure (.inr ())) s = Part.none := by
  rw [run, lowerPar_correct]
  exact forever s

end Silmaril.Isotope.LetParIter.While.Counter
