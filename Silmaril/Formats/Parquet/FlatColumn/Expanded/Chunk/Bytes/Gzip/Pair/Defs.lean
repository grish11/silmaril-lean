module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Defs

/-! Two distinct flat required INT32 columns in one row group. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk

/-- The two leaves and chunks occur in schema and footer order on the same
snapshot. The spans are disjoint in either physical order. Each cell is
present, and rows pair the column values at equal indices. -/
structure GzipPair {snapshot : Snapshot.Checked} {x y : String} (framing : Page.Limits)
    (xCol : Binding snapshot ⟨x, .int32, .required⟩) (yCol : Binding snapshot ⟨y, .int32, .required⟩)
    (group : Footer.RowGroup) (xs ys : List Int32) (rows : List (Int32 × Int32)) : Prop where
  distinct : x ≠ y
  schema : ∃ root, snapshot.metadata.schema = [root, xCol.leaf, yCol.leaf] ∧ root.numChildren = some 2
  groups : snapshot.metadata.rowGroups = [group]
  nonnegative : 0 ≤ group.numRows
  fileRows : snapshot.metadata.numRows = group.numRows
  columns : ∃ cx cy sx sy, group.columns = [cx, cy] ∧
    GzipChunk framing xCol group cx sx (xs.map some) ∧
    GzipChunk framing yCol group cy sy (ys.map some) ∧
    (sx.stop ≤ sy.start ∨ sy.stop ≤ sx.start)
  paired : rows = xs.zip ys

end Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk
