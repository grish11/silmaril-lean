module

public import Silmaril.SSA.Krishnaswami.Model.Consistent.Thms
public import Silmaril.SSA.Krishnaswami.Trans.Equivalence.Thms
public import Silmaril.SSA.Krishnaswami.EEC.Derived.Thms

/-!
# A signature incompatible with separation

Neel Krishnaswami, *ssa-v2*, notes/proofs.md §11.1 and
lean/SSA/Model/Consistent.lean. New Silmaril witness and proofs.
See NOTICES/KrishnaswamiSSA.
-/

@[expose] public section

namespace SSA.SequentialFoundations

/-- One pure instruction from unit to zero, no base types or other instructions. -/
def inconsistent : Sig where
  Base := Empty
  POp := Unit
  EOp := Empty
  psrc _ := .unit
  ptrg _ := .zero
  esrc := Empty.elim
  etrg := Empty.elim

end SSA.SequentialFoundations
