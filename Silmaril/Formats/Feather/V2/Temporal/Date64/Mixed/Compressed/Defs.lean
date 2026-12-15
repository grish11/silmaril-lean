module

public import Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Compressed.Reader.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Defs
public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Lz4.Defs
public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Zstd.Defs

/-! Independent compressed metadata, byte windows and logical slots.
Neither source-tree compactness nor whole-day validity defines a wire. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Compressed

open Arrow

/-- Empty descriptors, signed -1 slices and bounded dictionary-free
frames. LZ4 has at most one independent block. ZSTD uses the existing
ordered block grammar and preflight work bounds. -/
inductive Expansion (limits : Limits) (body : KBytes) (ds : List Buffer) :
    Codec → List KBytes → Nat → Prop where
  | lz4 {bs} : BodyCompression.Lz4Frame.BodyWire limits.lz4 body.len body ds bs →
      Expansion limits body ds .lz4 (bs.map (MixedDay.Lz4.piece body)) (MixedDay.Lz4.paddedSize bs)
  | zstd {bs} : MixedDay.Zstd.BodyAt limits.zstd body ds bs →
      Expansion limits body ds .zstd (bs.map (MixedDay.Zstd.piece body)) (MixedDay.Zstd.paddedSize bs)

/-- The compressed descriptors belong to the original Message. The
assignment uses the same nodes and the ordered, repacked descriptors. -/
structure RecordAt (limits : Limits) (sch msg body : KBytes) where
  schema : SchemaReader.Schema
  header : Metadata.Date64.Mixed.SchemaMessage limits.observation.ipc sch schema
  fields : List Mixed.Field
  binding : List.Forall₂ Binding schema.fields fields
  codec : Codec
  batch : RecordBatch
  metadata : Metadata.Lz4.BatchAt limits.observation.ipc msg batch body.len codec.tag
  nodes : batch.nodes.length = fields.length
  arity : batch.buffers.length = ((fields.map descriptor).map fun f => f.type.bufferCount).sum
  physicalLimit : body.len ≤ limits.observation.ipc.bodyBytes
  parts : List KBytes
  padded : Nat
  expansion : Expansion limits body batch.buffers codec parts padded
  assignment : MixedFlat.Assignment batch.rowCount (fields.map Mixed.Field.layout)
    batch.nodes [] (Writer.packBuffers 0 parts).1
  values : List Raw
  columns : PhysicalColumns (Writer.packBuffers 0 parts).2 fields assignment.groups values

/-- The padded logical extent is distinct from the codec's expansion
cap on unpadded bytes and the bound on the original physical body. -/
def Fits {limits : Limits} {sch msg body : KBytes} (w : RecordAt limits sch msg body) (prior : Nat) : Prop :=
  BodyCompression.Internal.compactSource 32 body = true ∧
  w.padded ≤ limits.observation.ipc.bodyBytes ∧
  prior + w.batch.rowCount ≤ limits.observation.totalRows ∧
  w.fields.length * (prior + w.batch.rowCount) ≤ limits.observation.totalCells

end Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Compressed
