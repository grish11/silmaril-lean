module

public import Silmaril.SSA.Isotope.LetParIter.While.Examples.Separation.Defs
public import Silmaril.SSA.Isotope.LetParIter.While.Equations.Thms
import Silmaril.Proofs.SSA.Isotope.LetParIter.While.Separation

/-! # A lawful product separating synchronized and independent guard visits -/

@[expose] public section

namespace Silmaril.Isotope.LetParIter.While.Counter

/-- Snapshot addition of signed changes supplies the full symmetric pairing.
This does not assert the ordered categorical interchange inequality. -/
def pairing : Elgot.ParallelPairing M where
  pair := snapshot
  natural := by exact Proofs.natural
  swap := by exact Proofs.swap
  assoc := by exact Proofs.assoc
  rightUnit := by exact Proofs.rightUnit

/-- Termination of both branches at the original input is necessary and sufficient. -/
theorem mem_join (x y : M Unit) (s t : Int) :
    ((), t) ∈ (fork snapshot x y).run s ↔
      ∃ l r, ((), l) ∈ x.run s ∧ ((), r) ∈ y.run s ∧ t = l + r - s :=
  Proofs.mem_join x y s t

/-- A nonreturning branch forces a nonreturning join, and this is the only cause. -/
theorem join_none (x y : M Unit) (s : Int) :
    (fork snapshot x y).run s = Part.none ↔ x.run s = Part.none ∨ y.run s = Part.none :=
  Proofs.join_none x y s

/-- The separate loops exit at 9 and 10 respectively. The shared test exits at 9. -/
theorem separate : (evalPar add (fun _ => test) snapshot independent).run 0 = Part.some ((), 19) :=
  Proofs.separate

theorem distinguishes :
    evalPar add (fun _ => test) snapshot program ≠
      evalPar add (fun _ => test) snapshot independent :=
  Proofs.distinguishes

/-- Distribution of a loop over a fork fails in the generated theory itself. -/
theorem not_generated :
    ¬ LetParIter.Equiv false Closed (lowerPar program .nil).2 (lowerPar independent .nil).2 :=
  fun h => distinguishes (evalPar_sound add (fun _ => test) pairing h)

end Silmaril.Isotope.LetParIter.While.Counter
