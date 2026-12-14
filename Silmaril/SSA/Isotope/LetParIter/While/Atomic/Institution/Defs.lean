module

public import Silmaril.SSA.Isotope.LetParIter.While.Atomic.Defs
public import Silmaril.Logic.WhileInstitution.Brookes.Defs

/-! # Sequential WHILE observations of partial-state returns -/

@[expose] public section

namespace Silmaril.Isotope.LetParIter.While.Atomic.Institution

open Silmaril.Semantics.While.Syntax (Cmd)

/-- Retain the initial and final stores of a successful unit return.
An undefined computation contributes no pair for that initial store. -/
def seqModel {σ : Type} {X Y : Type*} (atom : X → PartialState σ Unit)
    (guard : Y → PartialState σ Test) (p : Cmd X Y) : Set (σ × σ) :=
  {st | ((), st.2) ∈ (eval atom guard p).run st.1}

end Silmaril.Isotope.LetParIter.While.Atomic.Institution
