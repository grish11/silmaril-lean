module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Ordered.Defs
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Thms
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Groups.Thms
import Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Ordered
import Silmaril.Semantics.Relational.Table.Thms

/-! Complete projections, ordered rows and signed counts of required GZIP columns. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk

open Silmaril.Relational

variable {snapshot : Snapshot.Checked} {names : List String} {leaves : RequiredLeaves snapshot names}
  {framing : Page.Limits} {group : Footer.RowGroup} {values other : Fin names.length → List Int32}
  {parts : List (List (Fin names.length → Int32))} {rows : List (Fin names.length → Int32)}

/-- Once the snapshot and ordered names are fixed, so are all bindings. -/
theorem RequiredLeaves.unique (a b : RequiredLeaves snapshot names) : a = b :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Ordered.leaves_unique a b

/-- Schema leaf i+1 and footer chunk i have the same name. -/
theorem GzipChunks.identity (h : GzipChunks framing leaves group values) (i : Fin names.length) :
    snapshot.metadata.schema[i.val + 1]? = some (leaves.binding i).leaf ∧
      (group.columns[i.val]?).map (·.metadata.pathInSchema) = some [names[i.val]] := by
  obtain ⟨_, _, _, chunks⟩ := h
  obtain ⟨_, pos, k⟩ := chunks i
  exact ⟨by simpa [leaves.ordinal] using (leaves.binding i).leafAt,
    by simp [pos, k.2.2.1, (leaves.binding i).leafName]⟩

theorem GzipChunks.length (h : GzipChunks framing leaves group values) (i : Fin names.length) :
    (values i).length = group.numRows.toNat := by
  obtain ⟨_, _, _, chunks⟩ := h
  obtain ⟨_, _, k⟩ := chunks i
  exact k.length

theorem GzipChunks.unique (h : GzipChunks framing leaves group values) (k : GzipChunks framing leaves group other) :
    values = other :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Ordered.unique h k

/-- Transposition loses no slots. The complete projections are also sufficient. -/
theorem GzipOrderedGroup.iff_projections :
    GzipOrderedGroup framing leaves group rows ↔
      GzipChunks framing leaves group (fun i => rows.map (· i)) :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Ordered.projections

/-- The chunk lengths suffice to construct aligned rows. -/
theorem GzipChunks.assemble (h : GzipChunks framing leaves group values) :
    ∃ rows, GzipOrderedGroup framing leaves group rows ∧ ∀ i, rows.map (· i) = values i := by
  let cols : Int32Columns names.length := ⟨group.numRows.toNat, values, h.length⟩
  have k : GzipOrderedGroup framing leaves group cols.toRows := ⟨cols, h, rfl⟩
  exact ⟨_, k, congrFun ((GzipOrderedGroup.iff_projections.mp k).unique h)⟩

/-- Every row index selects the same slot of each independently witnessed column. -/
theorem GzipOrderedGroup.cell (h : GzipOrderedGroup framing leaves group rows)
    (k : GzipChunks framing leaves group values) (i : Fin names.length) (r : Nat) (hr : r < rows.length) :
    (values i)[r]? = some (rows[r] i) :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Ordered.cell h k i r hr

theorem GzipOrderedGroup.length (h : GzipOrderedGroup framing leaves group rows) :
    rows.length = group.numRows.toNat := by
  simpa only [List.length_map] using (GzipOrderedGroup.iff_projections.mp h).length ⟨0, leaves.nonempty⟩

theorem GzipOrderedGroup.unique : Relator.RightUnique (GzipOrderedGroup framing leaves) := by
  rintro _ _ _ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
  have same := hc.unique hd
  rw [AlignedColumns.ext (by rw [← c.length_eq ⟨0, leaves.nonempty⟩, same, d.length_eq]) same]

/-- File projections concatenate the full chunk values in footer group order. -/
theorem GzipOrdered.aligned (h : GzipOrdered framing leaves parts rows) :
    List.Forall₂ (fun g part => GzipChunks framing leaves g (fun i => part.map (· i)))
      snapshot.metadata.rowGroups parts ∧
    ∀ i, rows.map (· i) = (parts.map (fun part => part.map (· i))).flatten :=
  ⟨h.groups.imp (fun _ _ k => GzipOrderedGroup.iff_projections.mp k),
    fun _ => by rw [h.ordered, List.map_flatten]⟩

theorem GzipOrdered.counts (h : GzipOrdered framing leaves parts rows) :
    parts.map (fun xs => (xs.length : Int)) = snapshot.metadata.rowGroups.map Footer.RowGroup.numRows ∧
      (rows.length : Int) = snapshot.metadata.numRows := by
  rw [h.ordered, h.declared.1]
  exact groupCounts h.groups (fun _ _ k => k.length) h.declared.2

/-- Both the group boundaries and all rows in schema and footer order are fixed. -/
theorem GzipOrdered.unique {leaves' : RequiredLeaves snapshot names}
    {parts' : List (List (Fin names.length → Int32))} {rows' : List (Fin names.length → Int32)}
    (h : GzipOrdered framing leaves parts rows) (k : GzipOrdered framing leaves' parts' rows') :
    parts = parts' ∧ rows = rows' := by
  cases leaves.unique leaves'
  have same := GzipOrderedGroup.unique.forall₂ h.groups k.groups
  exact ⟨same, by rw [h.ordered, k.ordered, same]⟩

/-- Independent chunk witnesses in every group suffice to assemble a unique
ordered observation. No row or page reader result is required. -/
theorem GzipOrdered.assemble
    (declared : snapshot.metadata.numRows = (snapshot.metadata.rowGroups.map (·.numRows)).sum ∧
      ∀ group ∈ snapshot.metadata.rowGroups, 0 ≤ group.numRows)
    (chunks : ∀ g ∈ snapshot.metadata.rowGroups, ∃ vs, GzipChunks framing leaves g vs) :
    ∃! parts, GzipOrdered framing leaves parts parts.flatten := by
  obtain ⟨ps, ok⟩ := Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Ordered.parts
    chunks (fun _ _ h => h.assemble.imp fun _ k => k.1)
  have h : GzipOrdered framing leaves ps ps.flatten := ⟨declared, ok, rfl⟩
  exact ⟨ps, h, fun _ k => (k.unique h).1⟩

end Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk
