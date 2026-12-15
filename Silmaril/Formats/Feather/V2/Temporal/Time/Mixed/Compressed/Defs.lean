module

public import Silmaril.Formats.Feather.V2.Temporal.Time.Mixed.Compressed.Reader.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Time.Mixed.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Compressed.Defs

/-! Original compressed descriptors and independent per-buffer witnesses
determine the ordered logical buffers. Physical slot membership allows
out-of-day Time and fractional DATE64 values, even at present slots. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Temporal.Time.Mixed.Compressed

open Arrow hiding Limits
open Date64.Mixed.Compressed (Limits Codec Expansion)

/-- Expansion accounts for empty descriptors, signed -1 literals and
bounded dictionary-free frames. The original nodes govern the assignment
on the repacked body, including the exact null counts. -/
structure RecordAt (limits : Limits) (sch msg body : KBytes) where
  fields : List Mixed.Field
  header : Mixed.SchemaMessage limits.observation.ipc sch fields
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
  columns : List.Forall₂ (fun p x => Physical (Writer.packBuffers 0 parts).2 p.2 p.1 x)
    (fields.zip assignment.groups) values

/-- The selected codec's unpadded expansion and work caps are in
Expansion. These additional checks bound the source representation,
the aligned logical bytes and the cumulative observation. -/
def Fits {limits : Limits} {sch msg body : KBytes} (w : RecordAt limits sch msg body) (prior : Nat) : Prop :=
  BodyCompression.Internal.compactSource 32 body = true ∧
  w.padded ≤ limits.observation.ipc.bodyBytes ∧
  prior + w.batch.rowCount ≤ limits.observation.totalRows ∧
  w.fields.length * (prior + w.batch.rowCount) ≤ limits.observation.totalCells

end Silmaril.Formats.Feather.V2.Temporal.Time.Mixed.Compressed
