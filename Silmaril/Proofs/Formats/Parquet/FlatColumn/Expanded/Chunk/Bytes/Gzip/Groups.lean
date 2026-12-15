module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Groups.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Selected.Defs
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Groups

open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.FlatColumn
open Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk

variable {snapshot : Snapshot.Checked} {name : String}
  {binding : Binding snapshot ⟨name, .int32, .required⟩} {framing : Page.Limits}
  {parts : List (List (Option Int32))} {slots : List (Option Int32)}

private theorem groupUnique : Relator.RightUnique (GzipGroup framing binding) := by
  rintro group xs ys ⟨c, span, hc, hs, h, _⟩ ⟨c', span', hc', hs', k, _⟩
  cases (List.cons.inj (hc.symm.trans hc')).1
  cases Option.some.inj (hs.symm.trans hs')
  exact h.unique_gzip k

theorem unique {parts' : List (List (Option Int32))} {slots' : List (Option Int32)}
    (h : GzipColumn framing binding parts slots) (k : GzipColumn framing binding parts' slots') :
    parts = parts' ∧ slots = slots' := by
  have same := groupUnique.forall₂ h.groups k.groups
  exact ⟨same, by rw [h.ordered, k.ordered, same]⟩

theorem groupCounts {α : Type} {groups : List Footer.RowGroup} {parts : List (List α)}
    {R : Footer.RowGroup → List α → Prop} (h : List.Forall₂ R groups parts)
    (length : ∀ g xs, R g xs → xs.length = g.numRows.toNat)
    (nonneg : ∀ g ∈ groups, 0 ≤ g.numRows) :
    parts.map (fun xs => (xs.length : Int)) = groups.map Footer.RowGroup.numRows ∧
      (parts.flatten.length : Int) = (groups.map Footer.RowGroup.numRows).sum := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | @cons g xs gs rest head _ ih =>
    have signed : (xs.length : Int) = g.numRows := by
      rw [length g xs head, Int.toNat_of_nonneg (nonneg g List.mem_cons_self)]
    obtain ⟨counts, total⟩ := ih (fun g' mem => nonneg g' (List.mem_cons_of_mem _ mem))
    simp only [List.map_cons, List.flatten_cons, List.length_append, Int.natCast_add,
      List.sum_cons, signed, counts, total, and_self]

theorem counts (h : GzipColumn framing binding parts slots) :
    parts.map (fun xs => (xs.length : Int)) = snapshot.metadata.rowGroups.map Footer.RowGroup.numRows ∧
      (slots.length : Int) = snapshot.metadata.numRows := by
  rw [h.ordered, h.declared.1]
  refine groupCounts h.groups ?_ h.declared.2
  rintro _ _ ⟨_, _, _, _, bytes, _⟩
  obtain ⟨_, _, _, _, _, count⟩ := bytes
  exact count

theorem singleton {group : Footer.RowGroup} {column : Footer.ColumnChunk} {span : Footer.Span}
    (h : SelectedChunk PageBody.table framing binding group column span slots)
    (gzip : column.metadata.codec = 2) : GzipColumn framing binding [slots] slots := by
  refine ⟨h.schema, ?_, ?_, by simp⟩
  · simp [h.groups, h.fileRows, h.nonnegative]
  · rw [h.groups]
    change column.metadata.codec = ChunkCodec.gzip.id at gzip
    exact .cons ⟨column, span, h.columns, h.span, gzip ▸ h.bytes, h.path, h.physical,
      h.plain, gzip, h.dictionary, h.indexPage, h.values⟩ .nil

end Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Groups
