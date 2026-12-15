module

public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Writer.Defs

@[expose] public section

namespace Silmaril.Formats.Parquet.FlatProjection.Events.Int32Projection

variable {checked : Checked} {framing : Page.Limits} (p : Int32Projection checked framing)
  (j : Fin checked.snapshot.metadata.rowGroups.length)

/-- The native batch at footer group j, in request order. -/
def ipcBatch : Arrow.MixedFlat.Timestamp.Batch :=
  ⟨checked.snapshot.metadata.rowGroups[j.val].numRows.toNat, List.ofFn fun i => .int32 (p.slots i j)⟩

/-- Each field contributes a node, a validity bitmap and little-endian values. -/
def recordColumns : List (Arrow.FieldNode × List KBytes) :=
  List.ofFn fun i => (⟨(p.ipcBatch j).rowCount, (p.slots i j).countP Option.isNone⟩,
    (Arrow.Writer.ColumnValues.int32 (p.slots i j)).emit)

def recordBuffers : List Arrow.Buffer × KBytes :=
  Arrow.Writer.packBuffers 0 ((p.recordColumns j).flatMap Prod.snd)

def recordMessage : Arrow.Message :=
  ⟨.recordBatch ⟨(p.ipcBatch j).rowCount, (p.recordColumns j).map Prod.fst, (p.recordBuffers j).1⟩,
    (p.recordBuffers j).2.len⟩

def recordFrame : KBytes :=
  let metadata := Arrow.MetadataWriter.encode (p.recordMessage j)
  Arrow.StreamWriter.envelopeBytes metadata.len ++ (metadata ++ (p.recordBuffers j).2)

def recordBodySize (width rows : Nat) : Nat :=
  let bitmap := (rows + 7) / 8
  let values := 4 * rows
  width * (bitmap + Arrow.Writer.padding bitmap + (values + Arrow.Writer.padding values))

/-- Additional per-record limits. Width and cumulative budgets come from PrefixFits.
Metadata carries one 16-byte node and two 16-byte buffer descriptors per field. -/
structure RecordFits (output : Arrow.ObservationLimits) : Prop where
  rows : (p.ipcBatch j).rowCount ≤ output.ipc.rows
  signedRows : (p.ipcBatch j).rowCount < 2^63
  metadata : 104 + 48 * checked.width ≤ output.ipc.metadataBytes
  signedMetadata : 104 + 48 * checked.width < 2^31
  body : recordBodySize checked.width (p.ipcBatch j).rowCount ≤ output.ipc.bodyBytes
  signedBody : recordBodySize checked.width (p.ipcBatch j).rowCount < 2^63

end Silmaril.Formats.Parquet.FlatProjection.Events.Int32Projection
