module

public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Dispatch.File.Reader
public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Dispatch.Defs
public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Lz4.File.Defs

/-! Independent mixed IPC V5 file witnesses. The two schema locations,
footer index, marker and body windows are codec independent. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Temporal.MixedDay.Dispatch.File

open Arrow
open MixedFlat.Timestamp (Batch)
open Lz4.File (IndexAt body)

/-- Original indexed windows with independent per-record compression metadata. -/
def BlockAt (limits : Dispatch.Limits) (input : KBytes)
    (schema : SchemaReader.Schema) (b : FileBlock) (batch : Batch) (c : Codec) : Prop :=
  EnvelopeWire limits.observation.ipc input.toList b.offset (.metadata (b.metadataLength - 8)) ∧
    RecordAt limits schema 0 (input.slice (b.offset + 8) (b.metadataLength - 8)) (body input b) batch c

/-- Compactness applies only to slices whose metadata names a codec.
The record witness uniquely determines this tag. -/
def SourcesFit (limits : Dispatch.Limits) (input : KBytes)
    (schema : SchemaReader.Schema) (blocks : List FileBlock) : Prop :=
  ∀ b ∈ blocks, ∀ t c, BlockAt limits input schema b t c → c.Fits (body input b)

/-- Every block contributes one batch, even if it contains zero rows.
Compactness of the original body trees is separate from byte membership. -/
structure FileAt (limits : Dispatch.Limits) (input : KBytes)
    (schema : SchemaReader.Schema) (storage : MixedFlat.Timestamp.Stream) where
  blocks : List FileBlock
  index : IndexAt limits.observation.ipc input ⟨schema, storage.fields, blocks⟩
  records : List.Forall₂ (fun b t => ∃ c, BlockAt limits input schema b t c) blocks storage.batches
  rowLimit : (storage.batches.map Batch.rowCount).sum ≤ limits.observation.totalRows
  cellLimit : storage.fields.length * (storage.batches.map Batch.rowCount).sum ≤ limits.observation.totalCells

end Silmaril.Formats.Feather.V2.Temporal.MixedDay.Dispatch.File
