module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Pair.Defs
import Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Pair

/-! Schema identity, lossless row alignment and uniqueness for two GZIP columns. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk

variable {snapshot : Snapshot.Checked} {x y : String} {framing : Page.Limits}
  {xCol : Binding snapshot ⟨x, .int32, .required⟩} {yCol : Binding snapshot ⟨y, .int32, .required⟩}
  {group : Footer.RowGroup} {xs ys : List Int32} {rows : List (Int32 × Int32)}

/-- Distinct names determine the two ordinals from schema order alone. -/
theorem pair_ordinals (distinct : x ≠ y)
    (schema : ∃ root, snapshot.metadata.schema = [root, xCol.leaf, yCol.leaf] ∧ root.numChildren = some 2) :
    xCol.columnOrdinal = 0 ∧ yCol.columnOrdinal = 1 :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Pair.ordinals distinct schema

theorem GzipPairChunks.paths (h : GzipPairChunks framing xCol yCol group xs ys) :
    group.columns.map (·.metadata.pathInSchema) = [[x], [y]] := by
  obtain ⟨_, _, _, _, columns, left, right, _⟩ := h
  simp [columns, left.2.2.1, right.2.2.1, xCol.leafName, yCol.leafName]

/-- Pairing by index loses no values within a group. -/
theorem GzipPairChunks.aligned (h : GzipPairChunks framing xCol yCol group xs ys) :
    (xs.zip ys).map Prod.fst = xs ∧ (xs.zip ys).map Prod.snd = ys ∧
      (xs.zip ys).length = group.numRows.toNat :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Pair.aligned h

theorem GzipPairChunks.unique {xs' ys' : List Int32}
    (h : GzipPairChunks framing xCol yCol group xs ys)
    (k : GzipPairChunks framing xCol yCol group xs' ys') : xs = xs' ∧ ys = ys' :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Pair.unique h k

/-- Leaf ordinals 1 and 2 correspond to chunk ordinals 0 and 1 with these paths. -/
theorem GzipPair.identity (h : GzipPair framing xCol yCol group xs ys rows) :
    xCol.columnOrdinal = 0 ∧ yCol.columnOrdinal = 1 ∧
      group.columns.map (·.metadata.pathInSchema) = [[x], [y]] := by
  obtain ⟨a, b⟩ := pair_ordinals h.distinct h.schema
  exact ⟨a, b, h.columns.paths⟩

/-- Projecting the rows recovers both full columns without truncation.
Their common length agrees with the signed group and file counts. -/
theorem GzipPair.aligned (h : GzipPair framing xCol yCol group xs ys rows) :
    rows.map Prod.fst = xs ∧ rows.map Prod.snd = ys ∧
      (rows.length : Int) = group.numRows ∧ (rows.length : Int) = snapshot.metadata.numRows := by
  obtain ⟨a, b, n⟩ := h.columns.aligned
  rw [h.paired, h.fileRows, n, Int.toNat_of_nonneg h.nonnegative]
  exact ⟨a, b, rfl, rfl⟩

/-- Each row pairs the two values at its own index. -/
theorem GzipPair.row_at (h : GzipPair framing xCol yCol group xs ys rows) (i : Nat) (a b : Int32) :
    rows[i]? = some (a, b) ↔ xs[i]? = some a ∧ ys[i]? = some b := by
  rw [h.paired, List.getElem?_zip_eq_some]

/-- Fixing the bindings fixes both columns and all paired rows in order. -/
theorem GzipPair.unique {group' : Footer.RowGroup} {xs' ys' : List Int32} {rows' : List (Int32 × Int32)}
    (h : GzipPair framing xCol yCol group xs ys rows)
    (k : GzipPair framing xCol yCol group' xs' ys' rows') :
    xs = xs' ∧ ys = ys' ∧ rows = rows' := by
  cases (List.cons.inj (h.groups.symm.trans k.groups)).1
  obtain ⟨a, b⟩ := h.columns.unique k.columns
  exact ⟨a, b, by rw [h.paired, k.paired, a, b]⟩

end Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk
