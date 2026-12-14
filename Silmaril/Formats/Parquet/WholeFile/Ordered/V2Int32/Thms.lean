module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int32.Defs
public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Writer.Native.Thms
public import Silmaril.Semantics.Relational.LosslessBridge.Defs
import Silmaril.Semantics.Relational.Scan.Thms
import all Silmaril.Formats.Parquet.FlatProjection.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int32

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int32

open Silmaril.Relational

/-- The same bytes at fixed snapshot and page framing limits denote at most
one table, even with independently supplied snapshots and bindings. -/
theorem valid_lawful (limits : Snapshot.Limits) (framing : Page.Limits) :
    FormatRelation.Lawful (valid limits framing) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int32.valid_lawful limits framing

namespace File

variable {limits : Snapshot.Limits} {framing : Page.Limits} (file : File limits framing)

/-- The full schema and rows inhabit the independent byte-to-table relation. -/
theorem valid_denote : valid limits framing file.snapshot.bytes file.denote :=
  ⟨file, rfl, rfl⟩

/-- Any independent table for these bytes equals the one used for projection. -/
theorem valid_iff (table : Scan.Observation String Value) :
    valid limits framing file.snapshot.bytes table ↔ table = file.denote :=
  ⟨fun h => valid_lawful limits framing h file.valid_denote, fun eq => eq ▸ file.valid_denote⟩

/-- Bind the abstract projection index to the requested zero-based footer ordinal. -/
theorem selection_ordinal (q : Scan.Projection file.schema) (i : Fin q.width) :
    ((file.selection q).bindings i).ordinal = (q.index i).val :=
  file.leaves.ordinal (q.index i)

/-- Concatenating the rows of the projected batches gives exactly the
positional projection of the denoted table, including repeated positions. -/
theorem project_rows (q : Scan.Projection file.schema) :
    (file.parts.map fun part => (AlignedColumns.ofRows (q.project (Value := Value) part)).toRows).flatten =
      q.project file.denote.rows := by
  simp only [AlignedColumns.toRows_ofRows, Scan.Projection.project, File.denote]
  exact List.map_flatten.symm

/-- Independent per-position slots and transposed abstract rows specify
the same native fields, batch boundaries and nullable columns. -/
theorem projectedStream_eq (q : Scan.Projection file.schema) (raw : file.Uncompressed q) :
    (file.projection q raw).ipcStream = file.projectedStream q :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int32.projectedStream_eq file q raw

/-- Bounded conversion of a nonempty positional projection reads back as
the projected abstract table in footer batches. Only selected columns
need codec 0 and the executable column limits. -/
theorem convert_project {src : FlatProjection.Events.Limits} {out : Arrow.ObservationLimits}
    (file : File src.primitive.column.snapshot src.primitive.column.column.framing)
    (q : Scan.Projection file.schema) (raw : file.Uncompressed q) {ordinals : Array Nat}
    (request : FlatProjection.Events.OpenFits src (file.selection q) ordinals) (nonempty : 0 < ordinals.size)
    (groups : ∀ j, (file.projection q raw).GroupFits src.primitive.column.column j)
    (caps : (file.projection q raw).PrefixFits out) (fits : ∀ j, (file.projection q raw).RecordFits j out) :
    let bytes := (file.projection q raw).ipcWire
    FlatProjection.Events.ToIpc.convert src out file.snapshot.bytes ordinals = .ok bytes ∧
      Arrow.MixedFlat.Timestamp.read out bytes = .ok (file.projectedStream q) := by
  rw [← file.projectedStream_eq q raw]
  exact FlatProjection.Events.ToIpc.convert_int32_complete (checked := file.selection q) (limits := src)
    file.framed file.wire file.validated
    request nonempty (file.projection q raw) groups caps fits

end File
end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int32
