module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Defs

/-! Independent positional description of uncompressed V5 INT64 records.
The numeric bounds use only schema width and row count. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record

open Silmaril.Relational
open Arrow.RecursiveSchema.Batch.Writer (padded)

structure Column where
  declaration : String × FlatColumn.Layout
  slots : List (Option Int64)

namespace Column

def cells (c : Column) := c.slots.map fun x => some (x.map Arrow.RecursiveSchema.Binary.Rows.Value.int64)
def bits (c : Column) := c.slots.map fun x => x.map (fun _ => ())
def node (c : Column) : Arrow.FieldNode := ⟨c.slots.length, c.bits.countP Option.isNone⟩

/-- The word at a null slot is zero. Only the validity bit marks it null. -/
def pieces (c : Column) : List KBytes :=
  [Arrow.Writer.emitBitmap c.bits,
   Arrow.Writer.emitWords 8 (c.slots.map fun x => (x.getD 0).toUInt64.toNat)]

def Required (c : Column) : Prop := c.declaration.2 = .required → ∀ x ∈ c.slots, x.isSome

end Column

variable {s : Schema}

def columns (g : Scan.Columns s Cell) : List Column :=
  List.ofFn fun j => ⟨s.kind j, g.values j⟩

def RequiredSlots (g : Scan.Columns s Cell) : Prop :=
  ∀ i, (s.kind i).2 = .required → ∀ x ∈ g.values i, x.isSome

def extent (rows : Nat) := padded ((rows + 7) / 8) + padded (8 * rows)
def metadataSize (width : Nat) := Arrow.MetadataWriter.Wire.batchSize width (2 * width)

structure RecordBounds (ipc : Arrow.RecursiveSchema.Binary.Stream.Limits) (width rows : Nat) : Prop where
  rowsCap : rows ≤ ipc.schema.ipc.rows
  signedRows : rows < 2^63
  fields : width ≤ ipc.schema.ipc.fields
  depth : width > 0 → 0 < ipc.schema.depth
  slots : width * rows ≤ ipc.slots
  metadata : metadataSize width ≤ ipc.schema.ipc.metadataBytes
  signedMetadata : metadataSize width < 2^31
  body : width * extent rows ≤ ipc.schema.ipc.bodyBytes
  signedBody : width * extent rows < 2^63

def record (rows : Nat) (cs : List Column) : Arrow.RecursiveSchema.Batch.Writer.Encoded :=
  let (buffers, body) := Arrow.Writer.packBuffers 0 (cs.flatMap Column.pieces)
  ⟨⟨rows, cs.map Column.node, buffers⟩, body⟩

def frame (g : Scan.Columns s Cell) : KBytes :=
  let r := record g.rowCount (columns g)
  let metadata := Arrow.MetadataWriter.encode r.message
  Arrow.StreamWriter.envelopeBytes metadata.len ++ (metadata ++ r.body)

/-- Canonical schema and one record per group followed by modern EOS. -/
def wire (s : Schema) (groups : List (Scan.Columns s Cell)) : KBytes :=
  Arrow.RecursiveSchema.Stream.Writer.assemble (header s) (groups.map frame)

structure Bounds (ipc : Arrow.RecursiveSchema.Binary.Stream.Limits)
    (s : Schema) (groups : List (Scan.Columns s Cell)) : Prop where
  schema : SchemaBounds ipc s
  batches : groups.length ≤ ipc.schema.ipc.batches
  records : ∀ g ∈ groups, RecordBounds ipc s.width g.rowCount

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record
