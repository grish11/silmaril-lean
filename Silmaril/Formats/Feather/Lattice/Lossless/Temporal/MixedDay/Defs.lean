module

public import Silmaril.Formats.Feather.Lattice.Lossless.Temporal.Defs
public import Silmaril.Formats.Feather.Lattice.Lossless.Date32.Defs
public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Defs

/-! Ordered Scan overlap of Feather V1 and uncompressed V2. The logical
field at each position selects the interpretation of the signed words.
V1 DateMetadata and IPC DATE/DAY denote signed days since 1970-01-01.
V1's empty timestamp zone denotes no annotation. UTC remains distinct. -/

@[expose] public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.Temporal.MixedDay

open Arrow.MixedFlat.Timestamp (Batch Stream)
open V1.Physical (PhysicalColumn)

/-- Ordinary and timestamp columns keep their existing lossless mapping.
Only a nullable logical DAY field can produce the V1 date annotation. -/
inductive ColumnAt (batches : List Batch) (i : Nat) : Arrow.SchemaReader.Field → PhysicalColumn → Prop where
  | mixed {src f c} : V2.Temporal.FieldWire src f → Temporal.ColumnAt batches (f, i) c →
      ColumnAt batches i src c
  | day {name} (parts : List Date32.Days) : List.Forall₂ (Piece .int32 i) batches parts →
      ColumnAt batches i ⟨name, true, .date .day⟩ (Date32.column name parts.flatten)

/-- The original logical schema and the physical layout agree positionally.
Each column sees every batch in order, even for repeated names. -/
def Columns (schema : Arrow.SchemaReader.Schema) (storage : Stream) (cols : List PhysicalColumn) : Prop :=
  List.Forall₂ V2.Temporal.MixedDay.Storage schema.fields storage.fields ∧
    List.Forall₂ (fun p c => ColumnAt storage.batches p.2 p.1 c) schema.fields.zipIdx cols

/-- Only the row table flattens batch boundaries. -/
def Represents (schema : Arrow.SchemaReader.Schema) (storage : Stream) (obs : Ordered.Observation) : Prop :=
  ∃ cols, Columns schema storage cols ∧ ∃ h : Ordered.Aligned (rowCount storage) cols,
    obs = Ordered.ofColumns (rowCount storage) cols h

end Silmaril.Formats.Feather.Lattice.Lossless.Temporal.MixedDay
