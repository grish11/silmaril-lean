module

public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Readback.Projection.Defs

@[expose] public section

namespace Silmaril.Formats.Parquet.FlatProjection.Events.Int32Projection

variable {checked : Checked} {framing : Page.Limits} (p : Int32Projection checked framing)

/-- Primitive Arrow fields in request order, including repeated ordinals. -/
def ipcFields : List Arrow.Field :=
  List.ofFn fun i => ⟨p.name i, (p.layout i).repetition == .optional, .int32⟩

/-- The V5 Message prefix and the padded schema payload, excluding the envelope. -/
def schemaSize : Nat := 48 + Arrow.MetadataWriter.Wire.schemaPayloadSize p.ipcFields

def schemaFrame : KBytes :=
  Arrow.StreamWriter.envelopeBytes p.schemaSize ++ Arrow.MetadataWriter.Wire.schemaBytes p.ipcFields 0

/-- Limits checked before the first record. The total counts every slot
in every footer group, including nulls and repeated selections. -/
structure PrefixFits (output : Arrow.ObservationLimits) : Prop where
  fields : checked.width ≤ output.ipc.fields
  signed : p.schemaSize < 2^31
  metadata : p.schemaSize ≤ output.ipc.metadataBytes
  batches : checked.snapshot.metadata.rowGroups.length ≤ output.ipc.batches
  rows : p.batch.rowCount ≤ output.totalRows
  cells : checked.width * p.batch.rowCount ≤ output.totalCells

end Silmaril.Formats.Parquet.FlatProjection.Events.Int32Projection
