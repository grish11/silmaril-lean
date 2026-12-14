module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Pair.Defs
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Pair

open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.FlatColumn
open Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk

variable {snapshot : Snapshot.Checked} {x y : String} {framing : Page.Limits}
  {xCol : Binding snapshot ⟨x, .int32, .required⟩} {yCol : Binding snapshot ⟨y, .int32, .required⟩}
  {group : Footer.RowGroup} {xs ys : List Int32} {rows : List (Int32 × Int32)}

theorem identity (h : GzipPair framing xCol yCol group xs ys rows) :
    xCol.columnOrdinal = 0 ∧ yCol.columnOrdinal = 1 ∧
      group.columns.map (·.metadata.pathInSchema) = [[x], [y]] := by
  obtain ⟨root, schema, _⟩ := h.schema
  have different : xCol.leaf ≠ yCol.leaf := fun same =>
    h.distinct (xCol.leafName.symm.trans ((congrArg Footer.SchemaElement.name same).trans yCol.leafName))
  have xAt := xCol.leafAt
  have yAt := yCol.leafAt
  rw [schema] at xAt yAt
  refine ⟨?_, ?_, ?_⟩
  · rcases hi : xCol.columnOrdinal with _ | _ | i
    · rfl
    · simp [hi, Ne.symm different] at xAt
    · simp [hi] at xAt
  · rcases hi : yCol.columnOrdinal with _ | _ | i
    · simp [hi, different] at yAt
    · rfl
    · simp [hi] at yAt
  · obtain ⟨_, _, _, _, columns, left, right, _⟩ := h.columns
    simp [columns, left.2.2.1, right.2.2.1, xCol.leafName, yCol.leafName]

private theorem length {column : Footer.ColumnChunk} {span : Footer.Span}
    (h : GzipChunk framing xCol group column span (xs.map some)) :
    xs.length = group.numRows.toNat := by
  obtain ⟨_, _, _, _, _, count⟩ := h.2.1
  simpa only [List.length_map] using count

theorem aligned (h : GzipPair framing xCol yCol group xs ys rows) :
    rows.map Prod.fst = xs ∧ rows.map Prod.snd = ys ∧
      (rows.length : Int) = group.numRows ∧ (rows.length : Int) = snapshot.metadata.numRows := by
  obtain ⟨_, _, _, _, _, left, right, _⟩ := h.columns
  have same := (length left).trans (length right).symm
  have count : (rows.length : Int) = group.numRows := by
    rw [h.paired, List.length_zip, length left, length right, min_self, Int.toNat_of_nonneg h.nonnegative]
  exact ⟨h.paired.symm ▸ List.map_fst_zip (Nat.le_of_eq same),
    h.paired.symm ▸ List.map_snd_zip (Nat.le_of_eq same.symm),
    count, count.trans h.fileRows.symm⟩

private theorem columnUnique {column : Footer.ColumnChunk} {s t : Footer.Span}
    (h : GzipChunk framing xCol group column s (xs.map some))
    (k : GzipChunk framing xCol group column t (ys.map some)) : xs = ys := by
  cases Option.some.inj (h.1.symm.trans k.1)
  simpa using congrArg (List.filterMap id) (h.2.1.unique_gzip k.2.1)

theorem unique {group' : Footer.RowGroup} {xs' ys' : List Int32} {rows' : List (Int32 × Int32)}
    (h : GzipPair framing xCol yCol group xs ys rows)
    (k : GzipPair framing xCol yCol group' xs' ys' rows') :
    xs = xs' ∧ ys = ys' ∧ rows = rows' := by
  cases (List.cons.inj (h.groups.symm.trans k.groups)).1
  obtain ⟨cx, cy, _, _, columns, left, right, _⟩ := h.columns
  obtain ⟨cx', cy', _, _, columns', left', right', _⟩ := k.columns
  obtain ⟨rfl, tail⟩ := List.cons.inj (columns.symm.trans columns')
  cases (List.cons.inj tail).1
  have a := columnUnique left left'
  have b := columnUnique right right'
  exact ⟨a, b, by rw [h.paired, k.paired, a, b]⟩

end Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Pair
