module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Ordered.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Thms

/-! Complete projections, ordered rows and signed counts of required GZIP columns. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk

open Silmaril.Relational

variable {snapshot : Snapshot.Checked} {names : List String} {leaves : RequiredLeaves snapshot names}
  {framing : Page.Limits} {group : Footer.RowGroup} {values other : Fin names.length → List Int32}
  {parts : List (List (Fin names.length → Int32))} {rows : List (Fin names.length → Int32)}

/-- Schema leaf i+1 and footer chunk i have the same name. -/
theorem GzipChunks.identity (h : GzipChunks framing leaves group values) (i : Fin names.length) :
    snapshot.metadata.schema[i.val + 1]? = some (leaves.binding i).leaf ∧
      (group.columns[i.val]?).map (·.metadata.pathInSchema) = some [names[i.val]] :=
  CodecChunks.identity h i

theorem GzipChunks.length (h : GzipChunks framing leaves group values) (i : Fin names.length) :
    (values i).length = group.numRows.toNat :=
  CodecChunks.length h i

theorem GzipChunks.unique (h : GzipChunks framing leaves group values) (k : GzipChunks framing leaves group other) :
    values = other :=
  CodecChunks.unique h k

/-- Transposition loses no slots. The complete projections are also sufficient. -/
theorem GzipOrderedGroup.iff_projections :
    GzipOrderedGroup framing leaves group rows ↔
      GzipChunks framing leaves group (fun i => rows.map (· i)) :=
  CodecOrderedGroup.iff_projections

/-- The chunk lengths suffice to construct aligned rows. -/
theorem GzipChunks.assemble (h : GzipChunks framing leaves group values) :
    ∃ rows, GzipOrderedGroup framing leaves group rows ∧ ∀ i, rows.map (· i) = values i :=
  CodecChunks.assemble h

/-- Every row index selects the same slot of each independently witnessed column. -/
theorem GzipOrderedGroup.cell (h : GzipOrderedGroup framing leaves group rows)
    (k : GzipChunks framing leaves group values) (i : Fin names.length) (r : Nat) (hr : r < rows.length) :
    (values i)[r]? = some (rows[r] i) :=
  CodecOrderedGroup.cell h k i r hr

theorem GzipOrderedGroup.length (h : GzipOrderedGroup framing leaves group rows) :
    rows.length = group.numRows.toNat :=
  CodecOrderedGroup.length h

theorem GzipOrderedGroup.unique : Relator.RightUnique (GzipOrderedGroup framing leaves) :=
  fun _ _ _ h k => CodecOrderedGroup.unique ⟨_, h⟩ ⟨_, k⟩

/-- File projections concatenate the full chunk values in footer group order. -/
theorem GzipOrdered.aligned (h : GzipOrdered framing leaves parts rows) :
    List.Forall₂ (fun g part => GzipChunks framing leaves g (fun i => part.map (· i)))
      snapshot.metadata.rowGroups parts ∧
    ∀ i, rows.map (· i) = (parts.map (fun part => part.map (· i))).flatten :=
  CodecOrdered.aligned h

theorem GzipOrdered.counts (h : GzipOrdered framing leaves parts rows) :
    parts.map (fun xs => (xs.length : Int)) = snapshot.metadata.rowGroups.map Footer.RowGroup.numRows ∧
      (rows.length : Int) = snapshot.metadata.numRows :=
  CodecOrdered.counts h

/-- Both the group boundaries and all rows in schema and footer order are fixed. -/
theorem GzipOrdered.unique {leaves' : RequiredLeaves snapshot names}
    {parts' : List (List (Fin names.length → Int32))} {rows' : List (Fin names.length → Int32)}
    (h : GzipOrdered framing leaves parts rows) (k : GzipOrdered framing leaves' parts' rows') :
    parts = parts' ∧ rows = rows' :=
  CodecOrdered.unique h k

/-- Independent chunk witnesses in every group suffice to assemble a unique
ordered observation. No row or page reader result is required. -/
theorem GzipOrdered.assemble
    (declared : snapshot.metadata.numRows = (snapshot.metadata.rowGroups.map (·.numRows)).sum ∧
      ∀ group ∈ snapshot.metadata.rowGroups, 0 ≤ group.numRows)
    (chunks : ∀ g ∈ snapshot.metadata.rowGroups, ∃ vs, GzipChunks framing leaves g vs) :
    ∃! parts, GzipOrdered framing leaves parts parts.flatten :=
  CodecOrdered.assemble declared chunks

end Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk
