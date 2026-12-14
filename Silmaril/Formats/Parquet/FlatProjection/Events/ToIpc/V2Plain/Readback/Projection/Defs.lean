module

public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Projection.Defs
public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.Defs

public section

namespace Silmaril.Formats.Parquet.FlatProjection.Events.Int32Projection

/-- An independent native IPC observation. Each footer group contributes
one record batch. Columns follow the request order and retain all slots. -/
@[expose] def ipcStream {checked : Checked} {framing : Page.Limits} (p : Int32Projection checked framing) :
    Arrow.MixedFlat.Timestamp.Stream where
  fields := ToIpc.fields p.schema
  batches := List.ofFn fun j : Fin checked.snapshot.metadata.rowGroups.length =>
    ⟨checked.snapshot.metadata.rowGroups[j.val].numRows.toNat, List.ofFn fun i => .int32 (p.slots i j)⟩

end Silmaril.Formats.Parquet.FlatProjection.Events.Int32Projection
