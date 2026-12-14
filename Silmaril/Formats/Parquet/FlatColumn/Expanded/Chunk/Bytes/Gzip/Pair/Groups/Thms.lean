module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Pair.Groups.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Pair.Thms
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Groups.Thms

/-! Ordered, lossless pairing across all footer groups. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk

variable {snapshot : Snapshot.Checked} {x y : String} {framing : Page.Limits}
  {xCol : Binding snapshot ⟨x, .int32, .required⟩} {yCol : Binding snapshot ⟨y, .int32, .required⟩}
  {group : Footer.RowGroup} {parts : List (List (Int32 × Int32))} {rows : List (Int32 × Int32)}

/-- Both projections are full observations of the selected chunks. -/
theorem GzipPairGroup.aligned (h : GzipPairGroup framing xCol yCol group rows) :
    GzipPairChunks framing xCol yCol group (rows.map Prod.fst) (rows.map Prod.snd) ∧
      rows.length = group.numRows.toNat := by
  obtain ⟨xs, ys, chunks, rfl⟩ := h
  obtain ⟨a, b, n⟩ := chunks.aligned
  exact ⟨by rw [a, b]; exact chunks, n⟩

theorem GzipPairGroup.unique : Relator.RightUnique (GzipPairGroup framing xCol yCol) := by
  rintro g _ _ ⟨xs, ys, h, rfl⟩ ⟨xs', ys', k, rfl⟩
  obtain ⟨rfl, rfl⟩ := h.unique k
  rfl

/-- The same names and ordinals select the full columns at every footer position. -/
theorem GzipPairGroups.aligned (h : GzipPairGroups framing xCol yCol parts rows) :
    xCol.columnOrdinal = 0 ∧ yCol.columnOrdinal = 1 ∧
      List.Forall₂ (fun g part => GzipPairChunks framing xCol yCol g (part.map Prod.fst) (part.map Prod.snd))
        snapshot.metadata.rowGroups parts := by
  obtain ⟨a, b⟩ := pair_ordinals h.distinct h.schema
  exact ⟨a, b, h.groups.imp (fun _ _ k => k.aligned.1)⟩

/-- File row i pairs slot i in the two full projections concatenated in footer order. -/
theorem GzipPairGroups.row_at (h : GzipPairGroups framing xCol yCol parts rows) (i : Nat) (a b : Int32) :
    rows[i]? = some (a, b) ↔
      (parts.map (List.map Prod.fst)).flatten[i]? = some a ∧
      (parts.map (List.map Prod.snd)).flatten[i]? = some b := by
  have zipped := List.zip_of_prod (xs := parts.flatten) List.map_flatten List.map_flatten
  rw [h.ordered, zipped, List.getElem?_zip_eq_some]

/-- Agreement with the signed counts at each group boundary and for the file. -/
theorem GzipPairGroups.counts (h : GzipPairGroups framing xCol yCol parts rows) :
    parts.map (fun xs => (xs.length : Int)) = snapshot.metadata.rowGroups.map Footer.RowGroup.numRows ∧
      (rows.length : Int) = snapshot.metadata.numRows := by
  rw [h.ordered, h.declared.1]
  exact groupCounts h.groups (fun _ _ k => k.aligned.2) h.declared.2

/-- Fixing both bindings fixes the ordered rows and their segmentation. -/
theorem GzipPairGroups.unique {parts' : List (List (Int32 × Int32))} {rows' : List (Int32 × Int32)}
    (h : GzipPairGroups framing xCol yCol parts rows) (k : GzipPairGroups framing xCol yCol parts' rows') :
    parts = parts' ∧ rows = rows' := by
  have same := GzipPairGroup.unique.forall₂ h.groups k.groups
  exact ⟨same, by rw [h.ordered, k.ordered, same]⟩

/-- Include the one-group profile without constructing new chunk witnesses. -/
theorem GzipPair.toGroups {xs ys : List Int32} (h : GzipPair framing xCol yCol group xs ys rows) :
    GzipPairGroups framing xCol yCol [rows] rows := by
  refine ⟨h.distinct, h.schema, ?_, ?_, by simp⟩
  · simp [h.groups, h.fileRows, h.nonnegative]
  · rw [h.groups]; exact .cons ⟨xs, ys, h.columns, h.paired⟩ .nil

end Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk
