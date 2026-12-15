module

public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Zstd.Defs
import Silmaril.Proofs.Formats.Feather.V2.Temporal.MixedDay.Zstd.Expansion
import Silmaril.Formats.Feather.V2.Temporal.Metadata.Lz4.Thms
import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Reader.Thms
import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Thms
import Silmaril.Formats.Feather.V2.Temporal.Thms
import Silmaril.Formats.Arrow.Metadata.Thms
import Silmaril.Formats.Arrow.Writer.Thms
import Silmaril.Formats.Arrow.Writer.Packed.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.MixedDay.Zstd

open Silmaril.Formats.Arrow Silmaril.Formats.Feather.V2.Temporal
open Silmaril.Formats.Feather.V2.Temporal.MixedDay.Zstd

variable {limits : BodyCompression.Limits}
  {schema : SchemaReader.Schema} {prior : Nat} {message body : KBytes} {batch : MixedFlat.Timestamp.Batch}

public theorem complete (w : RecordAt limits schema prior message body batch)
    (compact : BodyCompression.Internal.compactSource 32 body = true) :
    readRecord limits schema prior message body = .ok batch := by
  have width := w.binding.length_eq ▸ w.width
  have fields := (MixedDay.Reader.bindings (i := 0)).mpr w.binding
  have metadata : BodyCompression.readMetadata limits.observation.ipc (w.fields.map MixedDay.Lz4.descriptorField)
      message = .ok ⟨w.record, body.len⟩ := by
    rw [← BodyCompression.readMetadataWith_zstd]
    exact Metadata.Lz4.read_metadata_with w.metadata (by simpa using width) (by simpa using w.nodes) w.arity
  have budget : Body.checkBudget limits.observation w.fields.length (prior + w.record.rowCount) = .ok () := by
    simp [Body.checkBudget, Nat.not_lt.mpr w.rowLimit, Nat.not_lt.mpr w.cellLimit]
  obtain ⟨out, decode, _, _, parts, wf, len, _⟩ := expand w.wire compact
  have size := len.le.trans w.logicalLimit
  let p := packed body w.expanded
  have rows := Nat.le_add_left w.record.rowCount prior
  have parsed : MixedFlat.Timestamp.readParsed limits.observation w.fields {w.record with buffers := p.1}
      p.2.len p.2 = .ok batch := by
    have h := read_parsed (limits := limits.observation) (record := {w.record with buffers := p.1})
      w.assignment w.columns wf (Writer.packBuffers_aligned ..) size
      (Writer.packBuffers_fits _) width w.metadata.budget (rows.trans w.rowLimit)
      ((Nat.mul_le_mul_left _ rows).trans w.cellLimit)
    simpa only [← w.rows] using h
  simp [readRecord, w.little, Nat.not_lt.mpr w.width, fields, metadata,
    budget, decode, parts, Except.mapError, bind, Except.bind]
  exact congrArg (Except.mapError Error.record) parsed

public theorem day_at (w : RecordAt limits schema prior message body batch)
    (compact : BodyCompression.Internal.compactSource 32 body = true)
    {i : Nat} {name : String} (pos : schema.fields[i]? = some ⟨name, true, .date .day⟩) :
    MixedDay.DayRead limits.observation.ipc (packed body w.expanded).2 w.assignment.groups batch.columns i := by
  obtain ⟨_, _, _, _, _, wf, len, _⟩ := expand w.wire compact
  have size := len.le.trans w.logicalLimit
  apply MixedDay.day_at wf size w.metadata.budget w.binding _ w.columns pos
  rw [w.assignment.buffersExact]
  exact Writer.packBuffers_fits _

end Silmaril.Proofs.Formats.Feather.V2.Temporal.MixedDay.Zstd
