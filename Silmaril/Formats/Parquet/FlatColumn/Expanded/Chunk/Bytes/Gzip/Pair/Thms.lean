module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Pair.Defs
import Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Pair

/-! Schema identity, lossless row alignment and uniqueness for two GZIP columns. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk

variable {snapshot : Snapshot.Checked} {x y : String} {framing : Page.Limits}
  {xCol : Binding snapshot ⟨x, .int32, .required⟩} {yCol : Binding snapshot ⟨y, .int32, .required⟩}
  {group : Footer.RowGroup} {xs ys : List Int32} {rows : List (Int32 × Int32)}

/-- Leaf ordinals 1 and 2 correspond to chunk ordinals 0 and 1 with these paths. -/
theorem GzipPair.identity (h : GzipPair framing xCol yCol group xs ys rows) :
    xCol.columnOrdinal = 0 ∧ yCol.columnOrdinal = 1 ∧
      group.columns.map (·.metadata.pathInSchema) = [[x], [y]] :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Pair.identity h

/-- Projecting the rows recovers both full columns without truncation.
Their common length agrees with the signed group and file counts. -/
theorem GzipPair.aligned (h : GzipPair framing xCol yCol group xs ys rows) :
    rows.map Prod.fst = xs ∧ rows.map Prod.snd = ys ∧
      (rows.length : Int) = group.numRows ∧ (rows.length : Int) = snapshot.metadata.numRows :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Pair.aligned h

/-- Each row pairs the two values at its own index. -/
theorem GzipPair.row_at (h : GzipPair framing xCol yCol group xs ys rows) (i : Nat) (a b : Int32) :
    rows[i]? = some (a, b) ↔ xs[i]? = some a ∧ ys[i]? = some b := by
  rw [h.paired, List.getElem?_zip_eq_some]

/-- Fixing the bindings fixes both columns and all paired rows in order. -/
theorem GzipPair.unique {group' : Footer.RowGroup} {xs' ys' : List Int32} {rows' : List (Int32 × Int32)}
    (h : GzipPair framing xCol yCol group xs ys rows)
    (k : GzipPair framing xCol yCol group' xs' ys' rows') :
    xs = xs' ∧ ys = ys' ∧ rows = rows' :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Pair.unique h k

end Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk
