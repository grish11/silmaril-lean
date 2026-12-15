module

public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Writer.Record.Defs
public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Writer.Thms
import Silmaril.Formats.Arrow.MetadataWriter.Record.Thms
import Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Writer.Record

public section

namespace Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc

open Arrow.MixedFlat.Timestamp.Writer (checkRecord compile emitRecord serialize)

variable {checked : Checked} {framing : Page.Limits} (p : Int32Projection checked framing)
  (j : Fin checked.snapshot.metadata.rowGroups.length) {output : Arrow.ObservationLimits}

/-- Ordered compilation derives equal lengths and required presence from the selected column witnesses. -/
theorem compile_int32_record :
    ((p.ipcStream.fields.zip (p.ipcBatch j).columns).zipIdx.mapM fun ((field, column), position) =>
      compile output (p.ipcBatch j).rowCount field column position) = .ok (p.recordColumns j) :=
  Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Writer.Record.compile_int32_record
    p j

/-- The ordered descriptors cover their exact payload windows in the padded body. -/
theorem packed_int32_record :
    (p.recordBuffers j).1.length = 2 * checked.width ∧
    (p.recordBuffers j).2.len = Int32Projection.recordBodySize checked.width (p.ipcBatch j).rowCount ∧
    (p.recordBuffers j).2.wf = true ∧ (p.recordBuffers j).2.len % 8 = 0 ∧
    Arrow.Writer.PackedWire (p.recordBuffers j).2.toList 0 ((p.recordColumns j).flatMap Prod.snd)
      (p.recordBuffers j).1 :=
  Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Writer.Record.packed_int32_record
    p j

/-- The writer accepts the record dimensions and byte budgets, including zero rows. -/
theorem checkRecord_int32 (caps : p.PrefixFits output) (fits : p.RecordFits j output) :
    checkRecord output p.ipcStream.fields (p.ipcBatch j) = .ok () :=
  Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Writer.Record.checkRecord_int32
    p j caps fits

/-- Body framing and FlatBuffers serialization succeed before metadata readback. -/
theorem record_int32_admitted (caps : p.PrefixFits output) (fits : p.RecordFits j output) :
    Arrow.StreamWriter.checkBody output.ipc (p.recordMessage j) (p.recordBuffers j).2 = .ok () ∧
      Arrow.MetadataWriter.serialize output.ipc (p.recordMessage j) =
        .ok (Arrow.MetadataWriter.encode (p.recordMessage j)) :=
  Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Writer.Record.record_int32_admitted
    p j caps fits

/-- The independently assembled record has a well-formed body and an exact metadata envelope. -/
theorem frame_int32_record (caps : p.PrefixFits output) (fits : p.RecordFits j output) :
    (p.recordFrame j).wf = true ∧
      (p.recordFrame j).len = 8 + (104 + 48 * checked.width) +
        Int32Projection.recordBodySize checked.width (p.ipcBatch j).rowCount ∧
      Arrow.readEnvelope output.ipc (p.recordFrame j) 0 = .ok (.metadata (104 + 48 * checked.width)) :=
  Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Writer.Record.frame_int32_record
    p j caps fits

/-- After layout and size admission, the remaining check for this record
is the internal FlatBuffers metadata comparison. -/
theorem emitRecord_int32_iff (caps : p.PrefixFits output) (fits : p.RecordFits j output) (bytes : KBytes) :
    emitRecord output p.ipcStream.fields (p.ipcBatch j) = .ok bytes ↔
      (let metadata := Arrow.MetadataWriter.encode (p.recordMessage j)
       Arrow.readMessage output.ipc (metadata.slice 0 metadata.len) = .ok (p.recordMessage j)) ∧
      bytes = p.recordFrame j :=
  Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Writer.Record.emitRecord_int32_iff
    p j caps fits bytes

/-- After stream, schema and record admission, serialization returns these ordered
frames and EOS exactly when each encoded record metadata window reads back.
The final mixed stream comparison in the checked writer is separate. -/
theorem serialize_int32_records_iff (caps : p.PrefixFits output) (fits : ∀ j, p.RecordFits j output)
    (bytes : KBytes) :
    serialize output p.ipcStream = .ok bytes ↔
      (∀ j, let metadata := Arrow.MetadataWriter.encode (p.recordMessage j)
            Arrow.readMessage output.ipc (metadata.slice 0 metadata.len) = .ok (p.recordMessage j)) ∧
      bytes = p.schemaFrame ++ (List.ofFn p.recordFrame).foldr (· ++ ·) Arrow.StreamWriter.eos :=
  Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Writer.Record.serialize_int32_records_iff
    p caps fits bytes

/-- The record limits imply exact readback of the FlatBuffers window used
inside the metadata writer. No metadata parser success is assumed. -/
theorem readMessage_int32_record (caps : p.PrefixFits output) (fits : p.RecordFits j output) :
    let metadata := Arrow.MetadataWriter.encode (p.recordMessage j)
    Arrow.readMessage output.ipc (metadata.slice 0 metadata.len) = .ok (p.recordMessage j) :=
  Arrow.MetadataWriter.readMessage_record_of_serialize (record_int32_admitted p j caps fits).2

/-- The actual mixed writer emits the independently packed and framed group. -/
theorem emitRecord_int32 (caps : p.PrefixFits output) (fits : p.RecordFits j output) :
    emitRecord output p.ipcStream.fields (p.ipcBatch j) = .ok (p.recordFrame j) :=
  (emitRecord_int32_iff p j caps fits _).mpr ⟨readMessage_int32_record p j caps fits, rfl⟩

/-- The serializer emits one record per footer group in order, including empty
groups, followed by EOS. Full native stream readback in Writer.emit is separate. -/
theorem serialize_int32_records (caps : p.PrefixFits output) (fits : ∀ j, p.RecordFits j output) :
    serialize output p.ipcStream =
      .ok (p.schemaFrame ++ (List.ofFn p.recordFrame).foldr (· ++ ·) Arrow.StreamWriter.eos) :=
  (serialize_int32_records_iff p caps fits _).mpr ⟨fun j => readMessage_int32_record p j caps (fits j), rfl⟩

end Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc
