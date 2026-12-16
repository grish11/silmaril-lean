module

public import Silmaril.SSA.RADKL.Boundary.Thms

/-! Public clients of the read-only comparison. See the
[guide](../../../docs/projects/compilers/ssa-v2/comparisons/ra-dkl.md). -/

@[expose] public section

namespace SSA.RADKL.Examples

open Nom Silmaril.SSA.RAMovingFrame

/-- Read at a location selected by the two previous replies. -/
def select (a b : Bool) : Code 3 Bool Bool :=
  Code.load (if a = b then 1 else 2)

/-- Any outcome after reusing the first reply is permitted with two reads.
This remains true when the shared histories grow between transitions. -/
theorem reuse : Included (.ask 0 fun v => select v v) (.ask 0 fun v => .ask 0 (select v)) :=
  refines_included (reuse_read 0 select)

/-- Apply the equivalence to a particular pinned store. -/
example (h : RA.WStore ℕ Bool) (ok : h ∈ compatible 1 Bool) :
    LogRefAt false (lower Boundary.discard) (lower Boundary.skip) h :=
  included_iff_log.mp Boundary.strict.1 h ok

example : ¬ Included Boundary.inspect Boundary.skip :=
  fun inc => Boundary.interruption.2.2 (inc _ _ _ _ Boundary.interruption.2.1)

end SSA.RADKL.Examples
