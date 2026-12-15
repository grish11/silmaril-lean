module

public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Dispatch.Reader
public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Lz4.File.Reader

/-! Opt-in mixed IPC V5 files. The
[pinned footer](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/File.fbs)
indexes physical extents without prescribing a codec. Probe each
visited record separately after checking the shared index. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Temporal.MixedDay.Dispatch.File

open Arrow
open MixedFlat.Timestamp (Batch)

inductive Error where
  | index (cause : Lz4.File.Error)
  | noBatch (ordinal : Nat)
  | record (ordinal : Nat) (cause : Dispatch.Error)
  deriving DecidableEq, Repr

/-- Match the envelope to the indexed metadata extent and pass the
original body slice to the selected reader for its exact length check. -/
def readBlock (limits : Dispatch.Limits) (input : KBytes)
    (schema : SchemaReader.Schema) (prior : Nat) (b : FileBlock) : Except Dispatch.Error Batch := do
  let ipc := limits.observation.ipc
  let env ← (readEnvelope ipc input b.offset).mapError .ipc
  let .metadata size := env | throw (.ipc (.malformed .metadataLength))
  if 8 + size ≠ b.metadataLength then throw (.ipc (.malformed .metadataLength))
  let raw ← (Arrow.readBody ipc input (b.offset + b.metadataLength) b.bodyLength).mapError .ipc
  Dispatch.readRecord limits schema prior (input.slice (b.offset + 8) size) raw

/-- Rows and cells accumulate. Byte and codec work caps apply afresh
to each record, including zero-row records. -/
def readBlocks (limits : Dispatch.Limits) (input : KBytes) (schema : SchemaReader.Schema) :
    Nat → Nat → List FileBlock → Except Error (List Batch)
  | _, _, [] => .ok []
  | i, prior, b :: bs => do
    let batch ← (readBlock limits input schema prior b).mapError (.record i)
    let rest ← readBlocks limits input schema (i + 1) (prior + batch.rowCount) bs
    return batch :: rest

/-- Check both schemas and the entire index. Read and budget only the
selected record. Other messages and payloads are unvisited. -/
def readAt (limits : Dispatch.Limits) (input : KBytes) (i : Nat) :
    Except Error MixedDay.Reader.Result := do
  let ix ← (Lz4.File.readIndex limits.observation.ipc input).mapError .index
  let some b := ix.blocks[i]? | throw (.noBatch i)
  let batch ← (readBlock limits input ix.schema 0 b).mapError (.record i)
  return ⟨ix.schema, ⟨ix.fields, [batch]⟩⟩

/-- Preserve the logical schema and one batch per footer entry in order. -/
def read (limits : Dispatch.Limits) (input : KBytes) : Except Error MixedDay.Reader.Result := do
  let ix ← (Lz4.File.readIndex limits.observation.ipc input).mapError .index
  let batches ← readBlocks limits input ix.schema 0 0 ix.blocks
  return ⟨ix.schema, ⟨ix.fields, batches⟩⟩

end Silmaril.Formats.Feather.V2.Temporal.MixedDay.Dispatch.File
