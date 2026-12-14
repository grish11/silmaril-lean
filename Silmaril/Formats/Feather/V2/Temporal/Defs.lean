module

public import Silmaril.Formats.Arrow.FileReader.Defs
public import Silmaril.Formats.Arrow.MixedFlat.Timestamp.Defs

/-! A bounded, uncompressed Feather V2 (IPC V5) file profile. The metadata
boundary is the existing normalized File.fbs / Schema.fbs / Message.fbs
parser on each delimited slice. Framing, assignment and column observations
are independent of the file, stream and record readers. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Temporal

open Arrow
open MixedFlat.Timestamp (Batch)

/-- Exact positional binding for the existing mixed reader. Absent and UTC
are distinct. A present empty string and other annotations are outside this
profile. None of the four timestamp units is rescaled. -/
inductive FieldWire : SchemaReader.Field → MixedFlat.Timestamp.Field → Prop where
  | int32 {name nullable} :
      FieldWire ⟨name, nullable, .primitive .int32⟩ ⟨name, nullable, .int32⟩
  | utf8 {name nullable} :
      FieldWire ⟨name, nullable, .primitive .utf8⟩ ⟨name, nullable, .utf8⟩
  | timestamp {name nullable unit zone} :
      (zone = none ∨ zone = some "UTC") →
      FieldWire ⟨name, nullable, .timestamp unit zone⟩
        ⟨name, nullable, .timestamp ⟨TimestampBatch.tickUnit unit, zone⟩⟩

/-- One signed little-endian word per row, including arbitrary words behind
null bits. Padding beyond the logical payload has no observable value. -/
structure TickWire (body : KBytes) (binding : TimestampBatch.Binding) (node : FieldNode)
    (bitmap data : Buffer) (counts : List (Option Int)) where
  words : List Int64
  slots : TimestampBatch.Column binding
  length : words.length = node.length
  extent : 8 * node.length ≤ data.length
  payload : (⟨(body.slice data.offset (8 * node.length)).toByteArray⟩ : Bytes) =
    Parquet.Plain.encodeInt64 words
  validity : Body.BitmapExtent (Body.sliceBuffer body bitmap) node.length
  bits : List.Forall₂ (TimestampBatch.SlotWire (Body.sliceBuffer body bitmap))
    (words.map binding.metadata.decode).zipIdx slots
  nulls : slots.countP Option.isNone = node.nullCount
  observed : counts = TimestampBatch.Writer.tickCounts slots

def ColumnWire (body : KBytes) (field : MixedFlat.Timestamp.Field) {rows : Nat}
    (group : MixedFlat.Group rows) (column : MixedFlat.Timestamp.Column) : Prop :=
  match field.kind, column with
  | .int32, .int32 xs => ∃ buffers,
      Body.nextColumn body .int32 group.buffers = some (buffers, []) ∧
      Body.ColumnWire group.node buffers (xs.map (Option.map Value.int32))
  | .utf8, .utf8 xs => ∃ buffers,
      Body.nextColumn body .utf8 group.buffers = some (buffers, []) ∧
      Body.ColumnWire group.node buffers (xs.map (Option.map Value.utf8))
  | .timestamp m, .timestamp xs => ∃ bitmap data,
      group.buffers = [bitmap, data] ∧ BuffersFit body.len 0 [bitmap, data] ∧
      Nonempty (TickWire body (field.timestampBinding m) group.node bitmap data xs)
  | _, _ => False

inductive ColumnsWire (body : KBytes) {rows : Nat} :
    List MixedFlat.Timestamp.Field → List (MixedFlat.Group rows) →
      List MixedFlat.Timestamp.Column → Prop where
  | nil : ColumnsWire body [] [] []
  | cons {field fields group groups column columns} :
      ColumnWire body field group column → ColumnsWire body fields groups columns →
      ColumnsWire body (field :: fields) (group :: groups) (column :: columns)

/-- The entire descriptor vector is partitioned in schema order over the
original file body. The assignment is a structural witness, not an execution. -/
structure RecordWire (limits : Limits) (input : KBytes) (fields : List MixedFlat.Timestamp.Field)
    (block : FileBlock) (batch : Batch) where
  record : RecordBatch
  envelope : EnvelopeWire limits input.toList block.offset (.metadata (block.metadataLength - 8))
  message : readMessage limits (input.slice (block.offset + 8) (block.metadataLength - 8)) =
    .ok ⟨.recordBatch record, block.bodyLength⟩
  bodyLimit : block.bodyLength ≤ limits.bodyBytes
  rowLimit : record.rowCount ≤ limits.rows
  rows : batch.rowCount = record.rowCount
  ordered : BuffersFit block.bodyLength 0 record.buffers
  assignment : MixedFlat.Assignment record.rowCount (fields.map MixedFlat.Timestamp.Field.layout)
    record.nodes [] record.buffers
  columns : ColumnsWire (input.slice (block.offset + block.metadataLength) block.bodyLength)
    fields assignment.groups batch.columns

/-- Reuse the ordered mixed observation, including batch cuts. The duplicate
schemas must agree before binding. The file EOS precedes the footer. -/
structure WholeWire (limits : ObservationLimits) (input : KBytes)
    (table : MixedFlat.Timestamp.Stream) where
  span : FileReader.FooterSpan input
  leading : input.read 0 6 = FileReader.magic
  padding : input.read 6 2 = 0
  trailing : input.read (input.len - 6) 6 = FileReader.magic
  lengthWord : input.read (input.len - 10) 4 = span.length
  signedLength : span.length < 2^31
  footerLimit : span.length ≤ limits.ipc.metadataBytes
  footer : SchemaReader.FileFooter
  footerMetadata : SchemaReader.readFileFooter limits.ipc (input.slice span.start span.length) =
    .ok footer
  schemaSize : Nat
  schemaPrefix : EnvelopeWire limits.ipc input.toList 8 (.metadata schemaSize)
  schemaMetadata : SchemaReader.readMessage limits.ipc (input.slice 16 schemaSize) = .ok footer.schema
  little : footer.schema.endianness = .little
  fields : List.Forall₂ FieldWire footer.schema.fields table.fields
  blocks : FileReader.BlocksFit span.start (16 + schemaSize) footer.blocks
  eos : EnvelopeWire limits.ipc input.toList (span.start - 8) .eos
  fieldLimit : table.fields.length ≤ limits.ipc.fields
  batchLimit : footer.blocks.length ≤ limits.ipc.batches
  rowLimit : (table.batches.map Batch.rowCount).sum ≤ limits.totalRows
  cellLimit : table.fields.length * (table.batches.map Batch.rowCount).sum ≤ limits.totalCells
  records : List.Forall₂ (fun block batch => Nonempty (RecordWire limits.ipc input table.fields block batch))
    footer.blocks table.batches

def Rel (limits : ObservationLimits) (input : KBytes) (table : MixedFlat.Timestamp.Stream) : Prop :=
  Nonempty (WholeWire limits input table)

/-- Rectangular, type-correct positional observations for table consumers. -/
def ColumnShape (rows : Nat) (field : MixedFlat.Timestamp.Field)
    (column : MixedFlat.Timestamp.Column) : Prop :=
  match field.kind, column with
  | .int32, .int32 xs => xs.length = rows
  | .utf8, .utf8 xs => xs.length = rows
  | .timestamp _, .timestamp xs => xs.length = rows
  | _, _ => False

/-- Consequence of membership. Each native read starts at the previous end
and charges all preceding rows. The last cursor is exactly eight bytes before
the footer, even when the index is empty. -/
inductive Reads (limits : ObservationLimits) (input : KBytes) (fields : List MixedFlat.Timestamp.Field)
    (footerStart : Nat) : Nat → Nat → List FileBlock → List Batch → Prop where
  | eos {rows cursor} : cursor + 8 = footerStart →
      readEnvelope limits.ipc input cursor = .ok .eos → Reads limits input fields footerStart rows cursor [] []
  | record {rows cursor block blocks batch batches} :
      block.offset = cursor →
      readEnvelope limits.ipc input cursor = .ok (.metadata (block.metadataLength - 8)) →
      MixedFlat.Timestamp.readRecord limits input fields rows cursor (block.metadataLength - 8) =
        .ok (batch, block.endOffset) →
      Reads limits input fields footerStart (rows + batch.rowCount) block.endOffset blocks batches →
      Reads limits input fields footerStart rows cursor (block :: blocks) (batch :: batches)

end Silmaril.Formats.Feather.V2.Temporal
