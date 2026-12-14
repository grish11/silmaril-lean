module

public import Silmaril.Formats.Feather.Lattice.Lossless.Ordered.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Defs
public import Silmaril.Formats.TimeSeriesTimestamp.Defs

/-! Common positional Scan view for mixed Feather timestamps. V1 exposes
nullable fields. Its empty timezone sentinel means no annotation, as in
Arrow 0.16.0 feather.cc (ColumnBuilder and the TimestampMetadata reader).
Only absent and exactly UTC annotations belong to the V2 mixed profile. -/

@[expose] public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.Temporal

open Arrow.MixedFlat.Timestamp (Field Kind Column Batch Stream)
open V1.Physical (PhysicalColumn)

def Supported (field : Field) : Prop :=
  field.nullable = true ∧ match field.kind with
    | .timestamp m => m.timezone = none ∨ m.timezone = some "UTC"
    | _ => True

/-- On the overlap this inverts the existing V1 semantic descriptor. -/
def annotation (m : ColumnarTimestamp.Arrow.Metadata) : V1.Category.Temporal :=
  .timestamp (Arrow.TimestampStream.Writer.Internal.unitCode m.unit) (m.timezone.getD "")

/-- The signed source word is shared by both observations. No narrowing
of an unbounded tick count or conversion between units is assumed. -/
def Slot : Kind → Type
  | .int32 => Int32
  | .utf8 => String
  | .timestamp _ => Int64

def logical : (k : Kind) → List (Option (Slot k)) → Column
  | .int32, xs => .int32 xs
  | .utf8, xs => .utf8 xs
  | .timestamp _, xs => .timestamp (xs.map (Option.map Int64.toInt))

def physical (name : String) : (k : Kind) → List (Option (Slot k)) → PhysicalColumn
  | .int32, xs => ⟨name, .int32, .fixed (xs.map (Option.map V1.Fixed.Scalar.int32))⟩
  | .utf8, xs => ⟨name, .utf8, .variable (xs.map (Option.map String.toByteArray))⟩
  | .timestamp m, xs =>
      ⟨name, .int64, .temporal (annotation m) (xs.map (Option.map V1.Fixed.Scalar.int64))⟩

/-- A piece is exactly the column at position i in one native batch. -/
def Piece (k : Kind) (i : Nat) (b : Batch) (xs : List (Option (Slot k))) : Prop :=
  b.columns[i]? = some (logical k xs) ∧ xs.length = b.rowCount

def ColumnAt (batches : List Batch) (p : Field × Nat) (c : PhysicalColumn) : Prop :=
  Supported p.1 ∧ ∃ parts, List.Forall₂ (Piece p.1.kind p.2) batches parts ∧
    c = physical p.1.name p.1.kind parts.flatten

/-- Include every field, even with repeated names or no batches. Concatenate
each column in batch order. No date, category or large UTF8 projection. -/
def Columns (t : Stream) (cols : List PhysicalColumn) : Prop :=
  List.Forall₂ (ColumnAt t.batches) t.fields.zipIdx cols

def rowCount (t : Stream) : Nat := (t.batches.map Batch.rowCount).sum

/-- Reuse the V1 feature-indexed Scan, including zero-width rows. The Scan
forgets batch cuts. The independent V2 witness and native reads retain them. -/
def Represents (t : Stream) (obs : Ordered.Observation) : Prop :=
  ∃ cols, Columns t cols ∧ ∃ h : Ordered.Aligned (rowCount t) cols,
    obs = Ordered.ofColumns (rowCount t) cols h

end Silmaril.Formats.Feather.Lattice.Lossless.Temporal
