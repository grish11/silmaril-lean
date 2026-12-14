module

public import Silmaril.SSA.Isotope.LetParIter.While.Defs

/-! # A loop with snapshot forks over an integer counter -/

@[expose] public section

namespace Silmaril.Isotope.LetParIter.While.Counter

abbrev M := PartialState Int

/-- Both branches start at the same counter. Join adds their signed changes.
This example supplies an operation, with no assumption of interleaving. -/
def snapshot : Parallel.ParOp M := fun x y s =>
  x s >>= fun a => y s >>= fun b => pure ((a.1, b.1), a.2 + b.2 - s)

def add (k : Int) : M Unit := fun s => pure ((), s + k)

/-- Even the final false test increments the counter. -/
def test : M Test := fun s => pure (if s < 8 then .inr () else .inl (), s + 1)

def body : M Unit := fork snapshot (add 1) (add 2)

end Silmaril.Isotope.LetParIter.While.Counter
