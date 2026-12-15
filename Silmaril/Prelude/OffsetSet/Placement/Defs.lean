module

public import Silmaril.Prelude.Span.Defs

/-! # Ordered field placement

All arithmetic is on natural byte counts. Alignment one imposes no
restriction. A zero-size field still has an index and an aligned start.
-/

@[expose] public section
namespace Silmaril.OffsetSet.Placement

universe u

structure Field where
  size : Nat
  align : Nat
  positive : 0 < align
  deriving DecidableEq, Repr

def Field.packed (size : Nat) : Field := ⟨size, 1, by decide⟩

def Field.toPair (f : Field) : Nat × Nat := (f.size, f.align)

def Field.ofPair? (p : Nat × Nat) : Option Field :=
  if h : 0 < p.2 then some ⟨p.1, p.2, h⟩ else none

/-- Reject the whole input if any alignment is zero. -/
def fields? (ps : List (Nat × Nat)) : Option (List Field) := ps.mapM Field.ofPair?

/-- Size is recovered from the span. Equal spans can have different indices. -/
structure Row where
  index : Nat
  span : Span
  align : Nat
  positive : 0 < align
  deriving DecidableEq, Repr

def Row.field (r : Row) : Field := ⟨r.span.length, r.align, r.positive⟩

/-- For positive alignment, the least multiple at or above the cursor. -/
def alignUp (cursor align : Nat) : Nat := (cursor + align - 1) / align * align

def Field.at (f : Field) (index cursor : Nat) : Row :=
  ⟨index, ⟨alignUp cursor f.align, f.size⟩, f.align, f.positive⟩

def placeFrom (index cursor : Nat) : List Field → List Row
  | [] => []
  | f :: fs =>
    let r := f.at index cursor
    r :: placeFrom (index + 1) r.span.stop fs

/-- The cursor advances to each field's exclusive end, including for empty markers. -/
def Placed (index cursor : Nat) : List Row → Nat → Prop
  | [], hi => cursor = hi
  | r :: rs, hi => r.index = index ∧ r.span.start = alignUp cursor r.align ∧
      Placed (index + 1) r.span.stop rs hi

def place (fs : List Field) : List Row := placeFrom 0 0 fs

private theorem placeFrom_length (index cursor : Nat) (fs : List Field) :
    (placeFrom index cursor fs).length = fs.length := by
  induction fs generalizing index cursor <;> simp_all [placeFrom]

@[simp] theorem place_length (fs : List Field) : (place fs).length = fs.length :=
  placeFrom_length 0 0 fs

def place? (ps : List (Nat × Nat)) : Option (List Row) := (fields? ps).map place

/-- Recompute offsets using alignment one. This removes alignment gaps. -/
def dense (sizes : List Nat) : List Row := place (sizes.map Field.packed)

def compact (fs : List Field) : List Row := dense (fs.map Field.size)

def spans (fs : List Field) : List Span := (place fs).map Row.span

/-- Labels are opaque. Repeated labels and repeated empty spans are allowed. -/
def placeLabelled {ι : Type u} (xs : List (ι × Field)) : List (ι × Row) :=
  (xs.map Prod.fst).zip (place (xs.map Prod.snd))

/-- Compute the final cursor without allocating the rows. -/
def extentFrom (cursor : Nat) : List Field → Nat
  | [] => cursor
  | f :: fs => extentFrom (alignUp cursor f.align + f.size) fs

def extent (fs : List Field) : Nat := extentFrom 0 fs

/-- The least common multiple works even for alignments that do not divide one another. -/
def alignment : List Field → Nat
  | [] => 1
  | f :: fs => f.align.lcm (alignment fs)

theorem alignment_pos (fs : List Field) : 0 < alignment fs := by
  induction fs with
  | nil => exact Nat.zero_lt_one
  | cons f _ ih => exact Nat.lcm_pos f.positive ih

def endOffset (fs : List Field) (tailPad : Bool) : Nat :=
  if tailPad then alignUp (extent fs) (alignment fs) else extent fs

/-- Left entries are original rows. Right entries are positive padding spans. -/
abbrev Piece := Sum Row Span

def Piece.span : Piece → Span
  | .inl r => r.span
  | .inr s => s

def gap (lo hi : Nat) : List Piece :=
  if lo < hi then [.inr ⟨lo, hi - lo⟩] else []

/-- Insert gaps before the ordered rows and up to the exclusive end. -/
def fillFrom (cursor hi : Nat) : List Row → List Piece
  | [] => gap cursor hi
  | r :: rs => gap cursor r.span.start ++ .inl r :: fillFrom r.span.stop hi rs

def pieces (fs : List Field) (tailPad : Bool) : List Piece :=
  fillFrom 0 (endOffset fs tailPad) (place fs)

def padding (fs : List Field) (tailPad : Bool) : List Span :=
  (pieces fs tailPad).filterMap Sum.getRight?

/-- Erase tags after filling holes. Field offsets and empty markers are retained. -/
def filled (fs : List Field) (tailPad : Bool) : List Span :=
  (pieces fs tailPad).map Piece.span

end Silmaril.OffsetSet.Placement
