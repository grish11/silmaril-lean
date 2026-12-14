module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Defs

/-! One flat REQUIRED V2 PLAIN INT32 GZIP column in footer row-group order. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk

variable {snapshot : Snapshot.Checked} {name : String}

/-- The group's sole column selects a byte-bound chunk on the original
snapshot. Each V2 page may store its values compressed or raw. -/
def GzipGroup (framing : Page.Limits) (binding : Binding snapshot ⟨name, .int32, .required⟩)
    (group : Footer.RowGroup) (slots : List (Option Int32)) : Prop :=
  ∃ column chunk, group.columns = [column] ∧
    Page.columnSpan snapshot.footer.start column.metadata = some chunk ∧
    ChunkBytes PageBody.table 2 framing snapshot.bytes chunk group.numRows.toNat slots ∧
    column.metadata.pathInSchema = [binding.leaf.name] ∧ column.metadata.physicalType = .int32 ∧
    0 ∈ column.metadata.encodings ∧ column.metadata.codec = 2 ∧
    column.metadata.dictionaryPageOffset = none ∧ column.metadata.indexPageOffset = none ∧
    column.metadata.numValues = group.numRows

/-- One observation per footer group, with the group boundaries retained.
`Footer.validate_signed_rowCounts` supplies the signed metadata conditions. -/
structure GzipColumn (framing : Page.Limits) (binding : Binding snapshot ⟨name, .int32, .required⟩)
    (parts : List (List (Option Int32))) (slots : List (Option Int32)) : Prop where
  schema : ∃ root, snapshot.metadata.schema = [root, binding.leaf] ∧ root.numChildren = some 1
  declared : snapshot.metadata.numRows = (snapshot.metadata.rowGroups.map (·.numRows)).sum ∧
    ∀ group ∈ snapshot.metadata.rowGroups, 0 ≤ group.numRows
  groups : List.Forall₂ (GzipGroup framing binding) snapshot.metadata.rowGroups parts
  ordered : slots = parts.flatten

end Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk
