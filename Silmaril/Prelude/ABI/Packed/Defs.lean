module

public import Silmaril.Prelude.ABI.Named.Defs

/-! # Treat padding as explicit alignment-one fields -/

@[expose] public section

namespace Silmaril.ABI.Plan

/-- The new placement uses alignment one. The original field keys and
alignments survive inside the tags. Padding has its own tag type. -/
def packed {α δ : Type*} (p : Plan α) (tailPad : Bool) (pad : Span → δ) :
    Plan (FieldLabel α ⊕ δ) :=
  ⟨(p.filledRows tailPad pad).map fun x => (x.1, .packed x.2.length)⟩

end Silmaril.ABI.Plan
