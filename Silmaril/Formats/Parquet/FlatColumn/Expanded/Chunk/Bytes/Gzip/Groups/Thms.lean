module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Groups.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Selected.Defs
import Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Groups

/-! Uniqueness and signed counts for one required GZIP column across footer groups. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk

variable {snapshot : Snapshot.Checked} {name : String}
  {binding : Binding snapshot ⟨name, .int32, .required⟩} {framing : Page.Limits}
  {parts : List (List (Option Int32))} {slots : List (Option Int32)}

/-- Both the list of group observations and their concatenation are unique. -/
theorem GzipColumn.unique {parts' : List (List (Option Int32))} {slots' : List (Option Int32)}
    (h : GzipColumn framing binding parts slots) (k : GzipColumn framing binding parts' slots') :
    parts = parts' ∧ slots = slots' :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Groups.unique h k

/-- Lift per-group lengths to the signed footer counts and their sum. -/
theorem groupCounts {α : Type} {groups : List Footer.RowGroup} {parts : List (List α)}
    {R : Footer.RowGroup → List α → Prop} (h : List.Forall₂ R groups parts)
    (length : ∀ g xs, R g xs → xs.length = g.numRows.toNat)
    (nonneg : ∀ g ∈ groups, 0 ≤ g.numRows) :
    parts.map (fun xs => (xs.length : Int)) = groups.map Footer.RowGroup.numRows ∧
      (parts.flatten.length : Int) = (groups.map Footer.RowGroup.numRows).sum :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Groups.groupCounts h length nonneg

/-- The observed lengths match the signed counts at every footer position and for the file. -/
theorem GzipColumn.counts (h : GzipColumn framing binding parts slots) :
    parts.map (fun xs => (xs.length : Int)) = snapshot.metadata.rowGroups.map Footer.RowGroup.numRows ∧
      (slots.length : Int) = snapshot.metadata.numRows :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Groups.counts h

/-- A GZIP selection under the existing singleton profile gives one group observation. -/
theorem SelectedChunk.toGzipColumn
    {group : Footer.RowGroup} {column : Footer.ColumnChunk} {span : Footer.Span}
    (h : SelectedChunk PageBody.table framing binding group column span slots)
    (gzip : column.metadata.codec = 2) : GzipColumn framing binding [slots] slots :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Groups.singleton h gzip

end Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk
