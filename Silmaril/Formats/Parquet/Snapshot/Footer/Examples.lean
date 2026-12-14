module

public import Silmaril.Formats.Parquet.Snapshot.Footer.Thms
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Examples
import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Examples
import Silmaril.Formats.Parquet.Snapshot.Footer.Wire.Thms
import Silmaril.Formats.Parquet.Footer.Validation.FlatInt32.Thms
import Silmaril.Formats.Parquet.Snapshot.Thms
import all Silmaril.Formats.Parquet.Footer.Validation.Defs

/-! The source of the reordered z, y request has three columns in footer
order y, x, z. Strict snapshot validation includes the unselected GZIP x. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32.Examples

open RequiredChunk.TwoColumnExamples (xColumn)

private theorem schemaValid : Footer.FlatInt32Schema metadata.schema := by
  refine ⟨_, _, rfl, rfl, rfl, .inl rfl, rfl, by decide, by decide, ?_⟩
  simp [leaf, RequiredChunk.MixedGzipExamples.leaf]

theorem footerValid : Footer.FlatInt32Valid 106 2 metadata where
  version := .inr rfl
  depthFits := by decide
  schema := schemaValid
  rows := rfl
  groups := by
    intro g mem
    cases List.mem_singleton.mp mem
    refine ⟨by decide, by decide, rfl, ?_⟩
    intro c pos
    change c ∈ [column "y" 52, xColumn, column "z" 79] at pos
    simp only [List.mem_cons, List.not_mem_nil, or_false] at pos
    rcases pos with rfl | rfl | rfl <;>
      simp [Footer.ColumnBounds, Footer.OptionalInterval, Footer.DataInterval, column, xColumn,
        RequiredChunk.TwoGroupExamples.column, RequiredChunk.MixedGzipExamples.column]

/-- The framed wire and semantic invariants suffice at schema depth two. -/
theorem zySnapshot :
    ∃ s, Snapshot.check (Failure := Unit) { maxSchemaDepth := 2 } source = .ok s ∧
      s.bytes = source ∧ s.footer = ⟨106, 234⟩ ∧ s.metadata = metadata ∧ s.groupAt 0 = some group := by
  have framed : Footer.Framed ({} : Footer.Limits).maxFooterBytes source ⟨106, 234⟩ := by
    constructor <;> decide +kernel
  obtain ⟨s, ok, bytes, span, retained⟩ := Snapshot.check_flat_int32_wire (Failure := Unit)
    (limits := { maxSchemaDepth := 2 }) framed (by rw [← framed.width]; exact fileMetadataWire) footerValid
  refine ⟨s, ok, bytes, span, retained, ?_⟩
  rw [(Snapshot.check_groups ok).2 0, retained]
  rfl

/-- Changing x's declared size alone moves its end from 52 to 107, one
byte into the footer. Both requested columns and every row count stay fixed. -/
theorem rejects_unselected_extent :
    let bad := { xColumn with metadata := { xColumn.metadata with totalCompressedSize := 103 } }
    let changed := { metadata with rowGroups := [{ group with columns := group.columns.set 1 bad }] }
    Footer.validate 106 2 changed = .error .pageInterval := by
  dsimp only [Footer.validate]
  rw [Footer.schemaLeaves_flat_int32 (depth := 2) schemaValid (by decide)]
  rfl

end Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32.Examples
