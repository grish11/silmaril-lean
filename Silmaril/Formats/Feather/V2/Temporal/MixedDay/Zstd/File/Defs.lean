module

public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Zstd.File.Reader
public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Zstd.Defs
public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Lz4.File.Defs

/-! Independent mixed IPC V5 file witnesses. The two schema locations,
footer index, marker and body windows are codec independent. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Temporal.MixedDay.Zstd.File

open Arrow
open MixedFlat.Timestamp (Batch)
open Lz4.File (IndexAt body)

/-- A standalone record in its original indexed windows. RecordAt
requires a stored ZSTD tag, ordered buffers, the work and expansion
bounds and the aligned logical byte limit. -/
structure BlockAt (limits : BodyCompression.Limits) (input : KBytes)
    (schema : SchemaReader.Schema) (b : FileBlock) (batch : Batch) where
  envelope : EnvelopeWire limits.observation.ipc input.toList b.offset (.metadata (b.metadataLength - 8))
  record : RecordAt limits schema 0
    (input.slice (b.offset + 8) (b.metadataLength - 8)) (body input b) batch

/-- Every block contributes one batch, even if it contains zero rows.
Compactness of the original body trees is separate from byte membership. -/
structure FileAt (limits : BodyCompression.Limits) (input : KBytes)
    (schema : SchemaReader.Schema) (storage : MixedFlat.Timestamp.Stream) where
  blocks : List FileBlock
  index : IndexAt limits.observation.ipc input ⟨schema, storage.fields, blocks⟩
  records : List.Forall₂ (fun b t => Nonempty (BlockAt limits input schema b t)) blocks storage.batches
  rowLimit : (storage.batches.map Batch.rowCount).sum ≤ limits.observation.totalRows
  cellLimit : storage.fields.length * (storage.batches.map Batch.rowCount).sum ≤ limits.observation.totalCells

end Silmaril.Formats.Feather.V2.Temporal.MixedDay.Zstd.File
