module

public import Silmaril.Prelude.ABI.Filling.Thms
public import Silmaril.Prelude.OffsetSet.Placement.Indexed.Defs

/-! # Indexed and tagged rows of an ABI plan -/

@[expose] public section

namespace Silmaril.ABI

open OffsetSet

universe u v w z
variable {α : Type u} {ι : Type v} {τ : Type w} {δ : Type z}

/-- The key retains position and alignment. Width is the length of the span. -/
abbrev FieldLabel (α : Type u) := (Nat × Nat) × α

def fieldRow (x : α × Placement.Row) : Named.Row (FieldLabel α) :=
  ((x.2.indexAlign, x.1), x.2.span)

/-- Tag padding separately from fields, even when a field has no name. -/
def Piece.toRow (pad : Span → δ) (e : Piece α) : Named.Row (FieldLabel α ⊕ δ) :=
  (match e with
    | .inl x => .inl (fieldRow x).1
    | .inr s => .inr (pad s), e.span)

/-- Expose an optional name on the outside of the label. Padding is anonymous. -/
def optionalLabel (f : α → Option ι × τ) : FieldLabel α ⊕ δ → Option ι × (FieldLabel τ ⊕ δ)
  | .inl (key, x) => ((f x).1, .inl (key, (f x).2))
  | .inr gap => (none, .inr gap)

/-- Reattach the optional name to field tags. Padding carries no name. -/
def restoreLabel : Option ι × (FieldLabel τ ⊕ δ) → FieldLabel (Option ι × τ) ⊕ δ
  | (name, .inl (key, t)) => .inl (key, (name, t))
  | (_, .inr gap) => .inr gap

@[simp] theorem restoreLabel_optionalLabel (x : FieldLabel (Option ι × τ) ⊕ δ) :
    restoreLabel (optionalLabel id x) = x := by cases x <;> rfl

namespace Plan

variable (p : Plan α) (tailPad : Bool) (pad : Span → δ)

def fieldRows : List (Named.Row (FieldLabel α)) := p.rows.map fieldRow

def paddingRows : List (Named.Row δ) := (p.padding tailPad).map fun s => (pad s, s)

def filledRows : List (Named.Row (FieldLabel α ⊕ δ)) :=
  (p.pieces tailPad).map (Piece.toRow pad)

@[simp] theorem fieldRows_spans : p.fieldRows.map Prod.snd = p.spans := by
  rw [fieldRows, List.map_map]
  change p.rows.map (Placement.Row.span ∘ Prod.snd) = _
  rw [← List.map_map, rows_erase]; rfl

@[simp] theorem paddingRows_spans : (p.paddingRows tailPad pad).map Prod.snd = p.padding tailPad := by
  simp [paddingRows, Function.comp_def]

@[simp] theorem filledRows_spans : (p.filledRows tailPad pad).map Prod.snd = p.filled tailPad := by
  rw [filledRows, List.map_map]
  exact p.pieces_spans tailPad

end Plan
end Silmaril.ABI
