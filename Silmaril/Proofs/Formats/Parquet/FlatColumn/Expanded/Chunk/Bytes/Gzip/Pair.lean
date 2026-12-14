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

theorem aligned (h : GzipPairChunks framing xCol yCol group xs ys) :
    (xs.zip ys).map Prod.fst = xs ∧ (xs.zip ys).map Prod.snd = ys ∧
      (xs.zip ys).length = group.numRows.toNat := by
  obtain ⟨_, _, _, _, _, left, right, _⟩ := h
  have same := left.length.trans right.length.symm
  exact ⟨List.map_fst_zip (Nat.le_of_eq same), List.map_snd_zip (Nat.le_of_eq same.symm),
    by rw [List.length_zip, left.length, right.length, min_self]⟩

theorem unique {xs' ys' : List Int32}
    (h : GzipPairChunks framing xCol yCol group xs ys)
    (k : GzipPairChunks framing xCol yCol group xs' ys') : xs = xs' ∧ ys = ys' := by
  obtain ⟨cx, cy, _, _, columns, left, right, _⟩ := h
  obtain ⟨cx', cy', _, _, columns', left', right', _⟩ := k
  obtain ⟨rfl, tail⟩ := List.cons.inj (columns.symm.trans columns')
  cases (List.cons.inj tail).1
  exact ⟨left.unique left', right.unique right'⟩

end Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Pair
