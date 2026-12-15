module

public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Lz4.File.Reader
public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Lz4.Defs

/-! Independent mixed IPC V5 file witnesses. A framing and schema
witness is shared by indexed and whole-file reads. The codec's tree
compactness guard is separate from byte membership. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Temporal.MixedDay.Lz4.File

open Arrow
open MixedFlat.Timestamp (Batch)

/-- Both metadata locations describe the same positional logical schema. -/
structure IndexAt (ipc : Limits) (input : KBytes) (ix : Index) where
  span : FileReader.FooterSpan input
  leading : input.read 0 6 = FileReader.magic
  padding : input.read 6 2 = 0
  trailing : input.read (input.len - 6) 6 = FileReader.magic
  lengthWord : input.read (input.len - 10) 4 = span.length
  signedLength : span.length < 2^31
  footer : Metadata.MixedDay.FooterAt ipc (input.slice span.start span.length) ⟨ix.schema, ix.blocks⟩
  schemaSize : Nat
  schemaPrefix : EnvelopeWire ipc input.toList 8 (.metadata schemaSize)
  message : Metadata.MixedDay.SchemaMessage ipc (input.slice 16 schemaSize) ix.schema
  binding : List.Forall₂ Storage ix.schema.fields ix.fields
  fits : FileReader.BlocksFit span.start (16 + schemaSize) ix.blocks
  marker : EnvelopeWire ipc input.toList (span.start - 8) .eos

def body (input : KBytes) (b : FileBlock) : KBytes :=
  input.slice (b.offset + b.metadataLength) b.bodyLength

/-- The body extent is the one in the index. RecordAt constrains the
Message length word to that same extent. This record stands alone. -/
structure BlockAt (limits : ObservationLimits) (codec : BodyCompression.Lz4Frame.Limits)
    (input : KBytes) (schema : SchemaReader.Schema) (b : FileBlock) (batch : Batch) where
  envelope : EnvelopeWire limits.ipc input.toList b.offset (.metadata (b.metadataLength - 8))
  record : RecordAt limits codec schema 0
    (input.slice (b.offset + 8) (b.metadataLength - 8)) (body input b) batch

/-- Every footer entry has exactly one record in order. The aggregate
bounds include all rows, even for a zero-column schema. Byte caps in
RecordAt apply to individual buffers or bodies, including alignment. -/
structure FileAt (limits : ObservationLimits) (codec : BodyCompression.Lz4Frame.Limits)
    (input : KBytes) (schema : SchemaReader.Schema) (storage : MixedFlat.Timestamp.Stream) where
  blocks : List FileBlock
  index : IndexAt limits.ipc input ⟨schema, storage.fields, blocks⟩
  records : List.Forall₂ (fun b batch => Nonempty (BlockAt limits codec input schema b batch))
    blocks storage.batches
  rowLimit : (storage.batches.map Batch.rowCount).sum ≤ limits.totalRows
  cellLimit : storage.fields.length * (storage.batches.map Batch.rowCount).sum ≤ limits.totalCells

/-- Only the indexed body slices enter the LZ4 compact-source check. -/
def Compact (input : KBytes) (blocks : List FileBlock) : Prop :=
  ∀ b ∈ blocks, BodyCompression.Internal.compactSource 32 (body input b) = true

end Silmaril.Formats.Feather.V2.Temporal.MixedDay.Lz4.File
