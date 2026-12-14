module

public import Silmaril.Formats.Feather.V1.FlatBuffers.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Defs

/-! Independent byte witnesses for the little-endian mixed IPC V5 profile.
All table addresses are relative to their delimited metadata slice. Field
slots and union tags follow Schema.fbs, Message.fbs and File.fbs. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Temporal.Metadata

open Arrow V1.FlatBuffers
open V1 (FBTable)

/-- A nonempty IPC vector also aligns the element area. -/
def VectorAt (s : KBytes) (t : FBTable) (slot stride align first count : Nat) : Prop :=
  VectorField s t slot stride first count ∧ (count = 0 ∨ first % align = 0)

def EmptyVector (s : KBytes) (t : FBTable) (slot stride : Nat) : Prop :=
  ∃ first, VectorField s t slot stride first 0

/-- An absent reference and a present zero-length string are distinct. -/
inductive TextAt (s : KBytes) (t : FBTable) (slot : Nat) : Option String → Prop where
  | absent : RefField s t slot none → TextAt s t slot none
  | present {pos : Nat} (text : String) :
      RefField s t slot (some pos) → pos % 4 = 0 →
      s.readLE pos 4 = some text.utf8ByteSize →
      pos + 4 + text.utf8ByteSize < s.len →
      s.readLE (pos + 4 + text.utf8ByteSize) 1 = some 0 →
      (s.slice (pos + 4) text.utf8ByteSize).toByteArray = text.toByteArray →
      TextAt s t slot (some text)

inductive TypeAt (s : KBytes) (t : FBTable) : Nat → SchemaReader.FieldType → Prop where
  | int32 : t.slots ≤ 2 → ScalarField s t 0 4 32 → ScalarField s t 1 1 1 →
      TypeAt s t 2 (.primitive .int32)
  | utf8 : t.slots = 0 → TypeAt s t 5 (.primitive .utf8)
  | timestamp {unit zone} : t.slots ≤ 2 → ScalarField s t 0 2 unit.code →
      TextAt s t 1 zone → TypeAt s t 10 (.timestamp unit zone)

/-- An omitted name defaults to empty, nullability to false and the timestamp
unit to SECOND. Zone policy is imposed separately by Temporal.FieldWire. -/
structure FieldAt (s : KBytes) (offset : Nat) (f : SchemaReader.Field) where
  field : FBTable
  payload : FBTable
  tag : Nat
  name : Option String
  link : UOffset s offset field.start
  layout : TableAt s field
  shape : field.slots ≤ 7
  label : TextAt s field 0 name
  nameEq : name.getD "" = f.name
  nullable : ScalarField s field 1 1 (if f.nullable then 1 else 0)
  typeTag : ScalarField s field 2 1 tag
  typeRef : RefField s field 3 (some payload.start)
  typeLayout : TableAt s payload
  kind : TypeAt s payload tag f.type
  dictionary : FieldAbsent s field 4
  children : EmptyVector s field 5 4
  custom : EmptyVector s field 6 4

/-- Shared by the Schema Message and the embedded footer schema. -/
structure SchemaAt (limits : Limits) (s : KBytes) (t : FBTable) (schema : SchemaReader.Schema) where
  first : Nat
  shape : t.slots ≤ 4
  endian : ScalarField s t 0 2 0
  little : schema.endianness = .little
  vector : VectorAt s t 1 4 4 first schema.fields.length
  budget : schema.fields.length ≤ limits.fields
  custom : EmptyVector s t 2 4
  features : EmptyVector s t 3 8
  fields : List.Forall₂ (fun i f => Nonempty (FieldAt s (first + 4 * i) f))
    (List.range schema.fields.length) schema.fields

structure RootAt (limits : Limits) (s : KBytes) (t : FBTable) : Prop where
  source : s.wf = true
  budget : s.len ≤ limits.metadataBytes
  root : UOffset s 0 t.start
  layout : TableAt s t
  shape : t.slots ≤ 5
  version : ScalarField s t 0 2 4
  custom : EmptyVector s t 4 4

structure MessageAt (limits : Limits) (s : KBytes) (tag length : Nat) where
  root : FBTable
  payload : FBTable
  header : RootAt limits s root
  typeTag : ScalarField s root 1 1 tag
  typeRef : RefField s root 2 (some payload.start)
  layout : TableAt s payload
  bodyLength : ScalarField s root 3 8 length
  signedLength : length < 2^63

def SchemaMessage (limits : Limits) (s : KBytes) (schema : SchemaReader.Schema) : Prop :=
  ∃ msg : MessageAt limits s 1 0, Nonempty (SchemaAt limits s msg.payload schema)

def LongAt (s : KBytes) (pos n : Nat) : Prop :=
  s.readLE pos 8 = some n ∧ n < 2^63

/-- A File.fbs Block has stride 24. Bytes 12–15 are struct padding. -/
def BlockAt (s : KBytes) (pos : Nat) (block : FileBlock) : Prop :=
  LongAt s pos block.offset ∧ s.readLE (pos + 8) 4 = some block.metadataLength ∧
    block.metadataLength < 2^31 ∧ LongAt s (pos + 16) block.bodyLength

structure FooterAt (limits : Limits) (s : KBytes) (footer : SchemaReader.FileFooter) where
  root : FBTable
  payload : FBTable
  first : Nat
  header : RootAt limits s root
  schemaRef : RefField s root 1 (some payload.start)
  layout : TableAt s payload
  schema : SchemaAt limits s payload footer.schema
  dictionaries : EmptyVector s root 2 24
  vector : VectorAt s root 3 24 8 first footer.blocks.length
  budget : footer.blocks.length ≤ limits.batches
  blocks : List.Forall₂ (fun i block => BlockAt s (first + 24 * i) block)
    (List.range footer.blocks.length) footer.blocks

/-- Node and buffer vectors use pairs of signed, nonnegative 64-bit words. -/
structure BatchAt (limits : Limits) (s : KBytes) (record : RecordBatch) (length : Nat) where
  msg : MessageAt limits s 3 length
  shape : msg.payload.slots ≤ 5
  rows : ScalarField s msg.payload 0 8 record.rowCount
  signed : record.rowCount < 2^63
  budget : record.rowCount ≤ limits.rows
  nodeStart : Nat
  bufferStart : Nat
  nodeVector : VectorAt s msg.payload 1 16 8 nodeStart record.nodes.length
  bufferVector : VectorAt s msg.payload 2 16 8 bufferStart record.buffers.length
  nodeLimit : record.nodes.length ≤ limits.fields
  bufferLimit : record.buffers.length ≤ 3 * limits.fields
  compression : FieldAbsent s msg.payload 3
  variadic : EmptyVector s msg.payload 4 8
  nodes : List.Forall₂ (fun i node =>
    LongAt s (nodeStart + 16 * i) node.length ∧ LongAt s (nodeStart + 16 * i + 8) node.nullCount)
    (List.range record.nodes.length) record.nodes
  buffers : List.Forall₂ (fun i b =>
    LongAt s (bufferStart + 16 * i) b.offset ∧ LongAt s (bufferStart + 16 * i + 8) b.length)
    (List.range record.buffers.length) record.buffers

/-- Original record and body witnesses with byte-level Message metadata. -/
structure RecordAt (limits : Limits) (input : KBytes) (fields : List MixedFlat.Timestamp.Field)
    (block : FileBlock) (batch : MixedFlat.Timestamp.Batch) where
  record : RecordBatch
  envelope : EnvelopeWire limits input.toList block.offset (.metadata (block.metadataLength - 8))
  metadata : BatchAt limits (input.slice (block.offset + 8) (block.metadataLength - 8))
    record block.bodyLength
  bodyLimit : block.bodyLength ≤ limits.bodyBytes
  rows : batch.rowCount = record.rowCount
  ordered : BuffersFit block.bodyLength 0 record.buffers
  assignment : MixedFlat.Assignment record.rowCount (fields.map MixedFlat.Timestamp.Field.layout)
    record.nodes [] record.buffers
  columns : ColumnsWire (input.slice (block.offset + block.metadataLength) block.bodyLength)
    fields assignment.groups batch.columns

/-- Stronger sufficient witness for the unchanged WholeWire API. The two
independent schemas must describe the same normalized fields in order. -/
structure FileAt (limits : ObservationLimits) (input : KBytes) (table : MixedFlat.Timestamp.Stream) where
  span : FileReader.FooterSpan input
  leading : input.read 0 6 = FileReader.magic
  padding : input.read 6 2 = 0
  trailing : input.read (input.len - 6) 6 = FileReader.magic
  lengthWord : input.read (input.len - 10) 4 = span.length
  signedLength : span.length < 2^31
  footer : SchemaReader.FileFooter
  index : FooterAt limits.ipc (input.slice span.start span.length) footer
  schemaSize : Nat
  schemaPrefix : EnvelopeWire limits.ipc input.toList 8 (.metadata schemaSize)
  schema : SchemaMessage limits.ipc (input.slice 16 schemaSize) footer.schema
  fields : List.Forall₂ FieldWire footer.schema.fields table.fields
  blocks : FileReader.BlocksFit span.start (16 + schemaSize) footer.blocks
  eos : EnvelopeWire limits.ipc input.toList (span.start - 8) .eos
  rowLimit : (table.batches.map MixedFlat.Timestamp.Batch.rowCount).sum ≤ limits.totalRows
  cellLimit : table.fields.length * (table.batches.map MixedFlat.Timestamp.Batch.rowCount).sum ≤ limits.totalCells
  records : List.Forall₂ (fun block batch => Nonempty (RecordAt limits.ipc input table.fields block batch))
    footer.blocks table.batches

end Silmaril.Formats.Feather.V2.Temporal.Metadata
