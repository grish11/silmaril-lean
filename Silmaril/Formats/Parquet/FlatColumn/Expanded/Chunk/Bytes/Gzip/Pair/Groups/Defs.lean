module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Pair.Defs

/-! Two flat required V2 PLAIN INT32 GZIP columns in footer row-group order. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk

variable {snapshot : Snapshot.Checked} {x y : String}

/-- Pair slots only after selecting both chunks in this group. -/
def GzipPairGroup (framing : Page.Limits)
    (xCol : Binding snapshot ⟨x, .int32, .required⟩) (yCol : Binding snapshot ⟨y, .int32, .required⟩)
    (group : Footer.RowGroup) (part : List (Int32 × Int32)) : Prop :=
  ∃ xs ys, GzipPairChunks framing xCol yCol group xs ys ∧ part = xs.zip ys

/-- Share the two schema bindings across every group. Retain the group
boundaries and concatenate the paired rows in footer order. -/
structure GzipPairGroups (framing : Page.Limits)
    (xCol : Binding snapshot ⟨x, .int32, .required⟩) (yCol : Binding snapshot ⟨y, .int32, .required⟩)
    (parts : List (List (Int32 × Int32))) (rows : List (Int32 × Int32)) : Prop where
  distinct : x ≠ y
  schema : ∃ root, snapshot.metadata.schema = [root, xCol.leaf, yCol.leaf] ∧ root.numChildren = some 2
  declared : snapshot.metadata.numRows = (snapshot.metadata.rowGroups.map (·.numRows)).sum ∧
    ∀ group ∈ snapshot.metadata.rowGroups, 0 ≤ group.numRows
  groups : List.Forall₂ (GzipPairGroup framing xCol yCol) snapshot.metadata.rowGroups parts
  ordered : rows = parts.flatten

end Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk
