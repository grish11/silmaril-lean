module

public import Silmaril.Prelude.ABI.Placement.Defs
public import Silmaril.Prelude.OffsetSet.Placement.Thms

/-! # Labelling a filled placement without inspecting its tags -/

@[expose] public section

namespace Silmaril.ABI

open OffsetSet

universe u v w
variable {α : Type u} {ι : Type v} {δ : Type w}

/-- A field retains its complete row and its user tag. Gaps have no field index. -/
abbrev Piece (α : Type u) := Sum (α × Placement.Row) Span

namespace Piece

def erase : Piece α → Placement.Piece
  | .inl (_, r) => .inl r
  | .inr s => .inr s

def span (e : Piece α) : Span := (erase e).span

/-- Consume exactly one tag for each field, including zero-size fields. -/
def label : (ps : List Placement.Piece) → (xs : List α) →
    (ps.filterMap Sum.getLeft?).length = xs.length → List (Piece α)
  | [], _, _ => []
  | .inr s :: ps, xs, h => .inr s :: label ps xs h
  | .inl r :: ps, x :: xs, h => .inl (x, r) :: label ps xs (Nat.succ.inj h)
  | .inl _ :: _, [], h => by simp [Sum.getLeft?] at h

end Piece

/-- Keep field tags and gaps in the placement engine's original order. -/
def Plan.pieces (p : Plan α) (tailPad : Bool) : List (Piece α) :=
  Piece.label (Placement.pieces p.fields tailPad) p.tags (by simp [fields, tags])

end Silmaril.ABI
