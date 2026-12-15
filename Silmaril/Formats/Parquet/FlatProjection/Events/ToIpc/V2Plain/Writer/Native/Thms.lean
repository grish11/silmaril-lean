module

public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Writer.Native.Defs
public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Writer.Record.Thms
public import Silmaril.Formats.Arrow.StreamWriter.Window.Defs
import Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Writer.Native

public section

namespace Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc

open Arrow.MixedFlat
open Arrow.StreamWriter (Window)

variable {checked : Checked} {framing : Page.Limits} (p : Int32Projection checked framing)
  (j : Fin checked.snapshot.metadata.rowGroups.length) {output : Arrow.ObservationLimits}

/-- The native reader assigns and decodes the packed INT32 body by position.
The body can have any well-formed byte tree with the specified contents. -/
theorem readParsed_int32_record (caps : p.PrefixFits output) (fits : p.RecordFits j output)
    {body : KBytes} (wf : body.wf = true) (bytes : body.toList = (p.recordBuffers j).2.toList) :
    Timestamp.readParsed output p.ipcStream.fields
      ⟨(p.ipcBatch j).rowCount, (p.recordColumns j).map Prod.fst, (p.recordBuffers j).1⟩
      (p.recordBuffers j).2.len body = .ok (p.ipcBatch j) :=
  Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Writer.Native.readParsed_int32_record
    p j caps fits wf bytes

/-- Inside an aligned stream window the actual reader recovers the witnessed
group and advances past exactly its frame. -/
theorem readRecord_int32_at (caps : p.PrefixFits output) (fits : p.RecordFits j output)
    {whole : KBytes} {start rows : Nat} (w : Window (p.recordFrame j) whole start)
    (aligned : start % 8 = 0) (total : rows + (p.ipcBatch j).rowCount ≤ p.batch.rowCount) :
    let size := Arrow.MetadataWriter.wireSize (p.recordMessage j)
    Arrow.readEnvelope output.ipc whole start = .ok (.metadata size) ∧
      Timestamp.readRecord output whole p.ipcStream.fields rows start size =
        .ok (p.ipcBatch j, start + (p.recordFrame j).len) :=
  Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Writer.Native.readRecord_int32_at
    p j caps fits w aligned total

/-- Starting immediately after the schema, native readback recovers every
footer group in order and terminates at the exact IPC EOS. -/
theorem readBatches_int32 (caps : p.PrefixFits output) (fits : ∀ j, p.RecordFits j output) :
    p.ipcWire.wf = true ∧
      Timestamp.readBatches output p.ipcWire p.ipcStream.fields output.ipc.batches 0 0
        (8 + p.schemaSize) = .ok p.ipcStream.batches :=
  Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Writer.Native.readBatches_int32
    p caps fits

/-- Only the normalized schema metadata read is assumed. The native reader
binds the fields, decodes all batches and passes the checked writer comparison. -/
theorem emit_int32_of_schema (caps : p.PrefixFits output) (fits : ∀ j, p.RecordFits j output)
    (schema : Arrow.SchemaReader.readMessage output.ipc (p.schemaFrame.slice 8 p.schemaSize) =
      .ok ⟨.little, p.ipcStream.fields.map fun f => ⟨f.name, f.nullable, .primitive .int32⟩⟩) :
    Timestamp.Writer.emit output p.ipcStream = .ok p.ipcWire ∧
      Timestamp.readSchema output.ipc p.ipcWire = .ok (p.ipcStream.fields, 8 + p.schemaSize) ∧
      Timestamp.read output p.ipcWire = .ok p.ipcStream :=
  Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Writer.Native.emit_int32_of_schema
    p caps fits schema

/-- For the independently framed flat INT32 source and admitted selected pages,
normalized schema readback suffices for exact conversion and native readback. -/
theorem convert_int32_of_schema {limits : Limits} {output : Arrow.ObservationLimits} {ordinals : Array Nat}
    (framed : Footer.Framed limits.primitive.column.snapshot.footer.maxFooterBytes
      checked.snapshot.bytes checked.snapshot.footer)
    (wire : Footer.Wire.Int32MetadataWire
      ⟨Footer.fileBytes checked.snapshot.bytes checked.snapshot.footer.start checked.snapshot.footer.stop,
        limits.primitive.column.snapshot.footer.compact, limits.primitive.column.snapshot.footer.varintMode⟩
      0 (Footer.footerLength checked.snapshot.bytes) checked.snapshot.metadata)
    (valid : Footer.FlatInt32Valid checked.snapshot.footer.start limits.primitive.column.snapshot.maxSchemaDepth
      checked.snapshot.metadata)
    (file : OpenFits limits checked ordinals) (nonempty : 0 < ordinals.size)
    (p : Int32Projection checked limits.primitive.column.column.framing)
    (groups : ∀ j, p.GroupFits limits.primitive.column.column j)
    (caps : p.PrefixFits output) (fits : ∀ j, p.RecordFits j output)
    (schema : Arrow.SchemaReader.readMessage output.ipc (p.schemaFrame.slice 8 p.schemaSize) =
      .ok ⟨.little, p.ipcStream.fields.map fun f => ⟨f.name, f.nullable, .primitive .int32⟩⟩) :
    convert limits output checked.snapshot.bytes ordinals = .ok p.ipcWire ∧
      Timestamp.read output p.ipcWire = .ok p.ipcStream := by
  obtain ⟨written, _, read⟩ := emit_int32_of_schema p caps fits schema
  exact ⟨by rw [convert_int32_of_wire framed wire valid file nonempty p groups, written]; rfl, read⟩

/-- The metadata window of the actual schema frame reads back in request order. -/
theorem readSchemaMessage_int32 {limits : Arrow.Limits} (width : checked.width ≤ limits.fields)
    (signed : p.schemaSize < 2^31) (cap : p.schemaSize ≤ limits.metadataBytes) :
    Arrow.SchemaReader.readMessage limits (p.schemaFrame.slice 8 p.schemaSize) =
      .ok ⟨.little, p.ipcStream.fields.map fun f => ⟨f.name, f.nullable, .primitive .int32⟩⟩ :=
  Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Writer.Native.readSchemaMessage_int32
    p width signed cap

/-- The explicit output limits suffice for both checked emission and native
readback of the independent ordered fields and per-group batches. -/
theorem emit_int32_complete (caps : p.PrefixFits output) (fits : ∀ j, p.RecordFits j output) :
    Timestamp.Writer.emit output p.ipcStream = .ok p.ipcWire ∧
      Timestamp.readSchema output.ipc p.ipcWire = .ok (p.ipcStream.fields, 8 + p.schemaSize) ∧
      Timestamp.read output p.ipcWire = .ok p.ipcStream :=
  emit_int32_of_schema p caps fits (readSchemaMessage_int32 p caps.fields caps.signed caps.metadata)

/-- A nonempty projection with independently witnessed codec-0 flat V2 PLAIN
INT32 pages converts to the specified IPC bytes and reads back through EOS.
Footer validation includes unselected chunk intervals. Page checks apply
only to requested positions. -/
theorem convert_int32_complete {limits : Limits} {output : Arrow.ObservationLimits} {ordinals : Array Nat}
    (framed : Footer.Framed limits.primitive.column.snapshot.footer.maxFooterBytes
      checked.snapshot.bytes checked.snapshot.footer)
    (wire : Footer.Wire.Int32MetadataWire
      ⟨Footer.fileBytes checked.snapshot.bytes checked.snapshot.footer.start checked.snapshot.footer.stop,
        limits.primitive.column.snapshot.footer.compact, limits.primitive.column.snapshot.footer.varintMode⟩
      0 (Footer.footerLength checked.snapshot.bytes) checked.snapshot.metadata)
    (valid : Footer.FlatInt32Valid checked.snapshot.footer.start limits.primitive.column.snapshot.maxSchemaDepth
      checked.snapshot.metadata)
    (file : OpenFits limits checked ordinals) (nonempty : 0 < ordinals.size)
    (p : Int32Projection checked limits.primitive.column.column.framing)
    (groups : ∀ j, p.GroupFits limits.primitive.column.column j)
    (caps : p.PrefixFits output) (fits : ∀ j, p.RecordFits j output) :
    convert limits output checked.snapshot.bytes ordinals = .ok p.ipcWire ∧
      Timestamp.read output p.ipcWire = .ok p.ipcStream :=
  convert_int32_of_schema framed wire valid file nonempty p groups caps fits
    (readSchemaMessage_int32 p caps.fields caps.signed caps.metadata)

end Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc
