module

public import Silmaril.Formats.Feather.V2.Temporal.Defs
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Readback

/-! Ordered native record reads on the original file. The existing flat
`FileReader.readRows` has no timestamp field. No top-level temporal file
reader or conversion to the flat Feather version lattice is assumed. -/

public section

namespace Silmaril.Formats.Feather.V2.Temporal

open Arrow

/-- Independent column witnesses give one typed slot per row in
each position, on original or expanded buffers. -/
theorem columns_shape {body : KBytes} {rows : Nat} {fields : List MixedFlat.Timestamp.Field}
    {groups : List (MixedFlat.Group rows)} {columns : List MixedFlat.Timestamp.Column}
    (w : ColumnsWire body fields groups columns) :
    List.Forall₂ (ColumnShape rows) fields columns :=
  Proofs.Formats.Feather.V2.Temporal.columns_shape w

/-- Decode one independently assigned, aligned body in field order. -/
theorem read_parsed {limits : ObservationLimits} {body : KBytes} {record : RecordBatch}
    {fields : List MixedFlat.Timestamp.Field} {columns : List MixedFlat.Timestamp.Column}
    (a : MixedFlat.Assignment record.rowCount (fields.map MixedFlat.Timestamp.Field.layout)
      record.nodes [] record.buffers)
    (wire : ColumnsWire body fields a.groups columns)
    (wf : body.wf = true) (align : body.len % 8 = 0) (size : body.len ≤ limits.ipc.bodyBytes)
    (ordered : BuffersFit body.len 0 record.buffers)
    (width : fields.length ≤ limits.ipc.fields) (bound : record.rowCount ≤ limits.ipc.rows)
    (r : record.rowCount ≤ limits.totalRows) (c : fields.length * record.rowCount ≤ limits.totalCells) :
    MixedFlat.Timestamp.readParsed limits fields record body.len body =
      .ok ⟨record.rowCount, columns⟩ :=
  Proofs.Formats.Feather.V2.Temporal.read_parsed a wire wf align size ordered width bound r c

/-- Bind normalized fields in order without changing names, units or annotations. -/
theorem bind_fields {source : List SchemaReader.Field} {fields : List MixedFlat.Timestamp.Field}
    (wire : List.Forall₂ FieldWire source fields) (start : Nat) :
    (source.zipIdx start).mapM (fun (f, i) => MixedFlat.Timestamp.bindField f i) = .ok fields :=
  Proofs.Formats.Feather.V2.Temporal.bind_fields wire start

/-- Recover the nullable signed words at the original mixed-body offsets. -/
theorem read_ticks {limits : Limits} {body : KBytes} {b : TimestampBatch.Binding}
    {node : FieldNode} {bitmap data : Buffer} {counts : List (Option Int)}
    (w : TickWire body b node bitmap data counts)
    (wf : body.wf = true) (align : body.len % 8 = 0) (size : body.len ≤ limits.bodyBytes)
    (fields : 0 < limits.fields) (rows : node.length ≤ limits.rows)
    (nulls : node.nullCount ≤ node.length ∧ (b.nullable = false → node.nullCount = 0))
    (ordered : BuffersFit body.len 0 [bitmap, data]) :
    TimestampBatch.decodeBatch limits b
      (TimestampStream.Ordered.columnMessage node.length body.len node bitmap data) body =
        .ok w.slots :=
  Proofs.Formats.Feather.V2.Temporal.read_ticks w wf align size fields rows nulls ordered

/-- Every independently witnessed block reads to its exact batch and indexed end. -/
theorem read_record {limits : ObservationLimits} {input : KBytes} {fields : List MixedFlat.Timestamp.Field}
    {block : FileBlock} {batch : MixedFlat.Timestamp.Batch} {prior : Nat}
    (w : RecordWire limits.ipc input fields block batch)
    (wf : input.wf = true) (prefixSize : 8 ≤ block.metadataLength)
    (aligned : (block.offset + block.metadataLength) % 8 = 0) (padded : block.bodyLength % 8 = 0)
    (inside : block.endOffset ≤ input.len) (width : fields.length ≤ limits.ipc.fields)
    (rows : prior + batch.rowCount ≤ limits.totalRows)
    (cells : fields.length * (prior + batch.rowCount) ≤ limits.totalCells) :
    readEnvelope limits.ipc input block.offset = .ok (.metadata (block.metadataLength - 8)) ∧
      MixedFlat.Timestamp.readRecord limits input fields prior block.offset (block.metadataLength - 8) =
        .ok (batch, block.endOffset) :=
  Proofs.Formats.Feather.V2.Temporal.read_record w wf prefixSize aligned padded inside width rows cells

/-- Check the footer span, bind the agreed schemas and read all indexed records
with cumulative budgets through the pre-footer EOS. -/
theorem read_file {limits : ObservationLimits} {input : KBytes} {table : MixedFlat.Timestamp.Stream}
    (w : WholeWire limits input table) :
    FileReader.readFooterSpan limits.ipc input = .ok w.span ∧
    readEnvelope limits.ipc input 8 = .ok (.metadata w.schemaSize) ∧
    (w.footer.schema.fields.zipIdx.mapM fun (f, i) => MixedFlat.Timestamp.bindField f i) =
      .ok table.fields ∧
    w.footer.blocks.length = table.batches.length ∧
    Reads limits input table.fields w.span.start 0 (16 + w.schemaSize) w.footer.blocks table.batches :=
  Proofs.Formats.Feather.V2.Temporal.read_file w

/-- Membership determines the ordered observation, including every batch cut. -/
theorem unique {limits : ObservationLimits} {input : KBytes} {x y : MixedFlat.Timestamp.Stream}
    (left : Rel limits input x) (right : Rel limits input y) : x = y :=
  Proofs.Formats.Feather.V2.Temporal.unique left right

/-- Every batch has exactly one typed column per field and one slot per row. -/
theorem shape {limits : ObservationLimits} {input : KBytes} {table : MixedFlat.Timestamp.Stream}
    (rel : Rel limits input table) {batch : MixedFlat.Timestamp.Batch} (mem : batch ∈ table.batches) :
    List.Forall₂ (ColumnShape batch.rowCount) table.fields batch.columns :=
  Proofs.Formats.Feather.V2.Temporal.shape rel mem

/-- A present empty timezone cannot acquire a UTC or naive binding. -/
theorem no_empty_zone (name : String) (nullable : Bool) (unit : SchemaReader.TimestampUnit)
    (field : MixedFlat.Timestamp.Field) :
    ¬ FieldWire ⟨name, nullable, .timestamp unit (some "")⟩ field := by
  intro h
  cases h with | timestamp zone => simp at zone

/-- The stream loop on the original file reaches the file EOS after the last
record, then rejects the remaining footer and trailer. -/
theorem stream_rejects_footer {limits : ObservationLimits} {input : KBytes}
    {table : MixedFlat.Timestamp.Stream} (w : WholeWire limits input table) :
    MixedFlat.Timestamp.readBatches limits input table.fields limits.ipc.batches 0 0 (16 + w.schemaSize) =
      .error (.batch table.batches.length .trailingBytes) :=
  Proofs.Formats.Feather.V2.Temporal.stream_rejects_footer w

end Silmaril.Formats.Feather.V2.Temporal
