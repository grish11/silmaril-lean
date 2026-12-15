module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Selected.Defs
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Selected

open Silmaril.Formats.Compression
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.FlatColumn
open Silmaril.Formats.Parquet.FlatColumn.Expanded
open Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk

variable {t : Lossless.Table Lossless.Bytes Int} {snapshot : Snapshot.Checked} {name : String}
  {binding : Binding snapshot ⟨name, .int32, .required⟩}
  {group : Footer.RowGroup} {column : Footer.ColumnChunk} {chunk : Footer.Span}
  {slots : List (Option Int32)}

/-- Use the same frames for the page-slot sum and the all-present column. -/
private theorem pageRows {codec : Int} {source : Silmaril.Formats.Bytes}
    {frames : List Page.Frame} {pages : List (List (Option Int32))}
    (rel : List.Forall₂ (FramePage t codec source) frames pages) :
    ∃ rows : List Int32, pages.flatten = rows.map some ∧
      (frames.map (pageSlots ∘ Page.Frame.value)).sum = rows.length := by
  induction rel with
  | nil => exact ⟨[], rfl, rfl⟩
  | @cons f page fs ps head _ ih =>
    obtain ⟨m, hm, _, _, _, plain⟩ := head
    obtain ⟨_, _, ints, count, _, rfl⟩ := plain
    have declared : pageSlots f.value = m.counts.numValues := by
      cases hk : f.value.kind <;> simp [pageMeta, hk] at hm
      simp [pageSlots, hk, ← hm.2]
    obtain ⟨rest, flatten, total⟩ := ih
    refine ⟨ints ++ rest, ?_, ?_⟩
    · simp only [List.flatten_cons, flatten, List.map_append]
    · simp only [List.map_cons, List.sum_cons, Function.comp_apply, declared, count,
        total, List.length_append]

theorem metadata_agrees {layout : Layout} {b : Binding snapshot ⟨name, .int32, layout⟩} {n : Nat}
    (h : SingleInt32Column b group column chunk) (count : n = group.numRows.toNat) :
    b.columnOrdinal = 0 ∧ column.metadata.pathInSchema = [name] ∧
      (n : Int) = snapshot.metadata.numRows ∧ (n : Int) = group.numRows ∧
      (n : Int) = column.metadata.numValues := by
  obtain ⟨root, schema, _⟩ := h.schema
  have present := b.leafAt
  rw [schema] at present
  have ordinal : b.columnOrdinal = 0 := by
    cases hi : b.columnOrdinal with
    | zero => rfl
    | succ i => simp [hi] at present
  have signed : (n : Int) = group.numRows := by rw [count, Int.toNat_of_nonneg h.nonnegative]
  exact ⟨ordinal, h.path.trans (congrArg (fun n => [n]) b.leafName),
    signed.trans h.fileRows.symm, signed, signed.trans h.values.symm⟩

theorem agrees {framing : Page.Limits}
    (h : SelectedChunk t framing binding group column chunk slots) :
    binding.columnOrdinal = 0 ∧ column.metadata.pathInSchema = [name] ∧
    ∃ rows : List Int32, slots = rows.map some ∧
      (rows.length : Int) = snapshot.metadata.numRows ∧
      (rows.length : Int) = group.numRows ∧ (rows.length : Int) = column.metadata.numValues := by
  obtain ⟨_, _, _, pages, flatten, count⟩ := h.bytes
  obtain ⟨rows, allPresent, _⟩ := pageRows pages
  have observed := flatten.trans allPresent
  rw [observed, List.length_map] at count
  obtain ⟨ordinal, path, counts⟩ := metadata_agrees h.toSingleInt32Column count
  exact ⟨ordinal, path, rows, observed, counts⟩

theorem columnWire {limits : Limits} {codec : CodecProfile}
    (h : SelectedChunk t limits.framing binding group column chunk slots)
    (id : column.metadata.codec = codec.id) :
    ColumnWireWith codec binding limits (fun m => FramePage t m.codec) 0 group slots := by
  obtain ⟨frames, pages, read, rel, flatten, count⟩ := h.bytes.framed
  obtain ⟨rows, present, total⟩ := pageRows rel
  refine ⟨column, chunk, frames, pages, h.groupAt, ?_, h.path, h.physical, h.values,
    id, h.span, read, ?_, rel, flatten, count⟩
  · rw [(agrees h).1, h.columns]
    rfl
  · rw [flatten, present, List.length_map] at count
    exact total.trans count

end Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Selected
