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
  {group : Footer.RowGroup} {xs ys : List Int32}

theorem ordinals (distinct : x ≠ y)
    (schema : ∃ root, snapshot.metadata.schema = [root, xCol.leaf, yCol.leaf] ∧ root.numChildren = some 2) :
    xCol.columnOrdinal = 0 ∧ yCol.columnOrdinal = 1 := by
  obtain ⟨root, schema, _⟩ := schema
  have different : xCol.leaf ≠ yCol.leaf := fun same =>
    distinct (xCol.leafName.symm.trans ((congrArg Footer.SchemaElement.name same).trans yCol.leafName))
  have xAt := xCol.leafAt
  have yAt := yCol.leafAt
  rw [schema] at xAt yAt
  constructor
  · rcases hi : xCol.columnOrdinal with _ | _ | i
    · rfl
    · simp [hi, Ne.symm different] at xAt
    · simp [hi] at xAt
  · rcases hi : yCol.columnOrdinal with _ | _ | i
    · simp [hi, different] at yAt
    · rfl
    · simp [hi] at yAt

private theorem length {column : Footer.ColumnChunk} {span : Footer.Span}
    (h : GzipChunk framing xCol group column span (xs.map some)) :
    xs.length = group.numRows.toNat := by
  obtain ⟨_, _, _, _, _, count⟩ := h.2.1
  simpa only [List.length_map] using count

theorem aligned (h : GzipPairChunks framing xCol yCol group xs ys) :
    (xs.zip ys).map Prod.fst = xs ∧ (xs.zip ys).map Prod.snd = ys ∧
      (xs.zip ys).length = group.numRows.toNat := by
  obtain ⟨_, _, _, _, _, left, right, _⟩ := h
  have same := (length left).trans (length right).symm
  exact ⟨List.map_fst_zip (Nat.le_of_eq same), List.map_snd_zip (Nat.le_of_eq same.symm),
    by rw [List.length_zip, length left, length right, min_self]⟩

private theorem columnUnique {column : Footer.ColumnChunk} {s t : Footer.Span}
    (h : GzipChunk framing xCol group column s (xs.map some))
    (k : GzipChunk framing xCol group column t (ys.map some)) : xs = ys := by
  cases Option.some.inj (h.1.symm.trans k.1)
  simpa using congrArg (List.filterMap id) (h.2.1.unique_gzip k.2.1)

theorem unique {xs' ys' : List Int32}
    (h : GzipPairChunks framing xCol yCol group xs ys)
    (k : GzipPairChunks framing xCol yCol group xs' ys') : xs = xs' ∧ ys = ys' := by
  obtain ⟨cx, cy, _, _, columns, left, right, _⟩ := h
  obtain ⟨cx', cy', _, _, columns', left', right', _⟩ := k
  obtain ⟨rfl, tail⟩ := List.cons.inj (columns.symm.trans columns')
  cases (List.cons.inj tail).1
  exact ⟨columnUnique left left', columnUnique right right'⟩

end Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Pair
