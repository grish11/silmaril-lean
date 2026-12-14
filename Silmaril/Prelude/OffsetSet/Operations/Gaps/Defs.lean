module

public import Silmaril.Prelude.OffsetSet.Operations.Overlay.Thms

/-! Cursor scan for holes in an already placed layout. Use `gaps` and
`fillGaps` from the theorem header for the checked interface. -/

@[expose] public section

namespace Silmaril.OffsetSet.Operations

/-- Emit a positive run only. -/
def prependGap (lo hi : Nat) (rest : List Span) : List Span :=
  if lo < hi then ⟨lo, hi - lo⟩ :: rest else rest

/-- Input must be sorted and disjoint, with positive fields inside the bounds.
An empty marker neither splits a gap nor moves the cursor backwards. -/
def gapRows : List Span → Nat → Nat → List Span
  | [], cursor, hi => prependGap cursor hi []
  | s :: xs, cursor, hi =>
    if s.length = 0 then gapRows xs cursor hi
    else prependGap cursor s.start (gapRows xs s.stop hi)

end Silmaril.OffsetSet.Operations
