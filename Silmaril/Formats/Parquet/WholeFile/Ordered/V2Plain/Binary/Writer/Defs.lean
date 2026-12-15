module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch.Defs

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer

open Silmaril.Relational
open Arrow.RecursiveSchema.Batch.Writer (padded listOffsets)

/-- One requested position, including the original null slots. -/
structure Column where
  declaration : String × WholeFile.Kind
  slots : List (Option (WholeFile.Value declaration.2))

namespace Column

def cells (c : Column) := c.slots.map fun x => some (x.map (value c.declaration.2))

def bits (c : Column) := c.slots.map fun x => x.map (fun _ => ())

def node (c : Column) : Arrow.FieldNode := ⟨c.slots.length, c.bits.countP Option.isNone⟩

def windows (xs : List (Option Bytes)) := xs.map fun x => (x.map Bytes.toList).getD []

def dataSize : Column → Nat
  | ⟨(_, .int32 _), _⟩ => 0
  | ⟨(_, .byteArray _), xs⟩ => ((windows xs).map List.length).sum

def bufferCount (c : Column) : Nat :=
  match c.declaration.2 with | .int32 _ => 2 | .byteArray _ => 3

def extent (c : Column) : Nat :=
  let n := c.slots.length
  padded ((n + 7) / 8) + match c.declaration.2 with
    | .int32 _ => padded (4 * n)
    | .byteArray _ => padded (4 * (n + 1)) + padded c.dataSize

/-- Validity distinguishes null from present empty even when both
advance the signed offset by zero. Binary payloads are raw octets. -/
def payloads : Column → List KBytes
  | ⟨(_, .int32 _), xs⟩ => [Arrow.Writer.emitWords 4 (xs.map fun x => (x.getD (0 : Int32)).toUInt32.toNat)]
  | ⟨(_, .byteArray _), xs⟩ =>
    let ws := windows xs
    [Arrow.Writer.emitWords 4 (listOffsets (ws.map List.length)),
      Arrow.Writer.emitWords 1 (ws.flatten.map UInt8.toNat)]

def pieces (c : Column) : List KBytes := Arrow.Writer.emitBitmap c.bits :: c.payloads

end Column

variable {s : Scan.Schema String WholeFile.Kind}

def columns (q : Scan.Projection s) (g : Scan.Columns s WholeFile.Value) : List Column :=
  List.ofFn fun j => ⟨s.kind (q.index j), g.values (q.index j)⟩

def metadataSize (cs : List Column) :=
  Arrow.MetadataWriter.Wire.batchSize cs.length (cs.map Column.bufferCount).sum

/-- Per-record limits on independently computed sizes. -/
structure RecordBounds (ipc : Arrow.RecursiveSchema.Binary.Stream.Limits) (rows : Nat) (cs : List Column) : Prop where
  rowsCap : rows ≤ ipc.schema.ipc.rows
  signedRows : rows < 2^63
  fields : cs.length ≤ ipc.schema.ipc.fields
  depth : cs.length > 0 → 0 < ipc.schema.depth
  slots : cs.length * rows ≤ ipc.slots
  offsets : ∀ c ∈ cs, c.dataSize < 2^31
  metadata : metadataSize cs ≤ ipc.schema.ipc.metadataBytes
  signedMetadata : metadataSize cs < 2^31
  body : (cs.map Column.extent).sum ≤ ipc.schema.ipc.bodyBytes
  signedBody : (cs.map Column.extent).sum < 2^63

/-- Pack the independent columns without using the planner's output. -/
def record (rows : Nat) (cs : List Column) : Arrow.RecursiveSchema.Batch.Writer.Encoded :=
  let (buffers, body) := Arrow.Writer.packBuffers 0 (cs.flatMap Column.pieces)
  ⟨⟨rows, cs.map Column.node, buffers⟩, body⟩

def frame (rows : Nat) (cs : List Column) : KBytes :=
  let r := record rows cs
  let metadata := Arrow.MetadataWriter.encode r.message
  Arrow.StreamWriter.envelopeBytes metadata.len ++ (metadata ++ r.body)

def schemaSize (q : Scan.Projection s) : Nat :=
  Arrow.RecursiveSchema.Writer.Wire.schemaPrefixSize q.width +
    (List.ofFn fun j => Arrow.RecursiveSchema.Writer.Wire.fieldPrefixSize (s.kind (q.index j)).1 0).sum

def header (q : Scan.Projection s) : KBytes :=
  Arrow.StreamWriter.envelopeBytes (schemaSize q) ++ Arrow.RecursiveSchema.Writer.Wire.metadataWith id (schema q)

/-- Independent V5 schema, one record per footer group and modern EOS. -/
def wire (q : Scan.Projection s) (groups : List (Scan.Columns s WholeFile.Value)) : KBytes :=
  Arrow.RecursiveSchema.Stream.Writer.assemble (header q) (groups.map fun g => frame g.rowCount (columns q g))

/-- Sufficient limits for serialization. The field and schema caps also
apply to files with no row groups. There is no aggregate body-size check. -/
structure Bounds (ipc : Arrow.RecursiveSchema.Binary.Stream.Limits)
    (q : Scan.Projection s) (groups : List (Scan.Columns s WholeFile.Value)) : Prop where
  batches : groups.length ≤ ipc.schema.ipc.batches
  fields : q.width ≤ ipc.schema.ipc.fields
  depth : q.width > 0 → ipc.schema.depth > 0
  metadata : schemaSize q ≤ ipc.schema.ipc.metadataBytes
  signedMetadata : schemaSize q < 2^31
  records : ∀ g ∈ groups, RecordBounds ipc g.rowCount (columns q g)

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer
