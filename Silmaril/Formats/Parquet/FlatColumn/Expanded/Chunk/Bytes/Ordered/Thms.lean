module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Defs
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Codec.Thms
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Groups.Thms
import Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered
import Silmaril.Semantics.Relational.Table.Thms

/-! Complete projections, ordered rows and signed counts of required columns. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk

open Silmaril.Relational

variable {snapshot : Snapshot.Checked} {names : List String} {leaves : RequiredLeaves snapshot names}
  {codecs codecs' : ChunkCodecs names.length} {framing : Page.Limits} {group : Footer.RowGroup}
  {values other : Fin names.length → List Int32}
  {parts : List (List (Fin names.length → Int32))} {rows : List (Fin names.length → Int32)}

/-- Once the snapshot and ordered names are fixed, so are all bindings. -/
theorem RequiredLeaves.unique (a b : RequiredLeaves snapshot names) : a = b :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.leaves_unique a b

/-- Schema leaf i+1 and footer chunk i have the same name. -/
theorem CodecChunks.identity (h : CodecChunks codecs framing leaves group values) (i : Fin names.length) :
    snapshot.metadata.schema[i.val + 1]? = some (leaves.binding i).leaf ∧
      (group.columns[i.val]?).map (·.metadata.pathInSchema) = some [names[i.val]] := by
  obtain ⟨_, _, _, chunks⟩ := h
  obtain ⟨_, pos, k⟩ := chunks i
  exact ⟨by simpa [leaves.ordinal] using (leaves.binding i).leafAt,
    by simp [pos, k.2.2.1, (leaves.binding i).leafName]⟩

/-- The declared codec is fixed by the footer position, even for a raw page. -/
theorem CodecChunks.pinned (h : CodecChunks codecs framing leaves group values) (i : Fin names.length) :
    (group.columns[i.val]?).map (·.metadata.codec) = some (codecs group i).id := by
  obtain ⟨_, _, _, chunks⟩ := h
  obtain ⟨_, pos, k⟩ := chunks i
  simp [pos, k.pinned]

theorem CodecChunks.length (h : CodecChunks codecs framing leaves group values) (i : Fin names.length) :
    (values i).length = group.numRows.toNat := by
  obtain ⟨_, _, _, chunks⟩ := h
  obtain ⟨_, _, k⟩ := chunks i
  exact k.length

theorem CodecChunks.unique (h : CodecChunks codecs framing leaves group values)
    (k : CodecChunks codecs' framing leaves group other) :
    values = other :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.unique h k

/-- Transposition loses no slots. The complete projections are also sufficient. -/
theorem CodecOrderedGroup.iff_projections :
    CodecOrderedGroup codecs framing leaves group rows ↔
      CodecChunks codecs framing leaves group (fun i => rows.map (· i)) :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.projections

/-- The chunk lengths suffice to construct aligned rows. -/
theorem CodecChunks.assemble (h : CodecChunks codecs framing leaves group values) :
    ∃ rows, CodecOrderedGroup codecs framing leaves group rows ∧ ∀ i, rows.map (· i) = values i := by
  let cols : Int32Columns names.length := ⟨group.numRows.toNat, values, h.length⟩
  have k : CodecOrderedGroup codecs framing leaves group cols.toRows := ⟨cols, h, rfl⟩
  exact ⟨_, k, congrFun ((CodecOrderedGroup.iff_projections.mp k).unique h)⟩

/-- Every row index selects the same slot of each independently witnessed column. -/
theorem CodecOrderedGroup.cell (h : CodecOrderedGroup codecs framing leaves group rows)
    (k : CodecChunks codecs' framing leaves group values) (i : Fin names.length) (r : Nat) (hr : r < rows.length) :
    (values i)[r]? = some (rows[r] i) :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.cell h k i r hr

theorem CodecOrderedGroup.length (h : CodecOrderedGroup codecs framing leaves group rows) :
    rows.length = group.numRows.toNat := by
  simpa only [List.length_map] using (CodecOrderedGroup.iff_projections.mp h).length ⟨0, leaves.nonempty⟩

theorem CodecOrderedGroup.unique :
    Relator.RightUnique (fun g rs => ∃ cs, CodecOrderedGroup cs framing leaves g rs) := by
  rintro _ _ _ ⟨_, c, hc, rfl⟩ ⟨_, d, hd, rfl⟩
  have same := hc.unique hd
  rw [AlignedColumns.ext (by rw [← c.length_eq ⟨0, leaves.nonempty⟩, same, d.length_eq]) same]

/-- File projections concatenate the full chunk values in footer group order. -/
theorem CodecOrdered.aligned (h : CodecOrdered codecs framing leaves parts rows) :
    List.Forall₂ (fun g part => CodecChunks codecs framing leaves g (fun i => part.map (· i)))
      snapshot.metadata.rowGroups parts ∧
    ∀ i, rows.map (· i) = (parts.map (fun part => part.map (· i))).flatten :=
  ⟨h.groups.imp (fun _ _ k => CodecOrderedGroup.iff_projections.mp k),
    fun _ => by rw [h.ordered, List.map_flatten]⟩

/-- Read the declared codec at any admitted footer position. -/
theorem CodecOrdered.pinned (h : CodecOrdered codecs framing leaves parts rows)
    (j : Fin snapshot.metadata.rowGroups.length) (i : Fin names.length) :
    let g := snapshot.metadata.rowGroups[j.val]
    (g.columns[i.val]?).map (·.metadata.codec) = some (codecs g i).id :=
  (h.aligned.1.get j.isLt (h.groups.length_eq ▸ j.isLt)).pinned i

/-- Assignments agree on every observed chunk. No equality is needed
off the footer's row-group list. -/
theorem CodecOrdered.codec_eq {leaves' : RequiredLeaves snapshot names}
    {parts' : List (List (Fin names.length → Int32))} {rows' : List (Fin names.length → Int32)}
    (h : CodecOrdered codecs framing leaves parts rows) (k : CodecOrdered codecs' framing leaves' parts' rows')
    (j : Fin snapshot.metadata.rowGroups.length) (i : Fin names.length) :
    codecs snapshot.metadata.rowGroups[j.val] i = codecs' snapshot.metadata.rowGroups[j.val] i :=
  ChunkCodec.id_injective (Option.some.inj ((h.pinned j i).symm.trans (k.pinned j i)))

theorem CodecOrdered.counts (h : CodecOrdered codecs framing leaves parts rows) :
    parts.map (fun xs => (xs.length : Int)) = snapshot.metadata.rowGroups.map Footer.RowGroup.numRows ∧
      (rows.length : Int) = snapshot.metadata.numRows := by
  rw [h.ordered, h.declared.1]
  exact groupCounts h.groups (fun _ _ k => k.length) h.declared.2

/-- Both the group boundaries and all rows in schema and footer order are fixed. -/
theorem CodecOrdered.unique {leaves' : RequiredLeaves snapshot names}
    {parts' : List (List (Fin names.length → Int32))} {rows' : List (Fin names.length → Int32)}
    (h : CodecOrdered codecs framing leaves parts rows) (k : CodecOrdered codecs' framing leaves' parts' rows') :
    parts = parts' ∧ rows = rows' := by
  cases leaves.unique leaves'
  have same := (CodecOrderedGroup.unique (framing := framing) (leaves := leaves)).forall₂
    (h.groups.imp fun _ _ a => ⟨codecs, a⟩) (k.groups.imp fun _ _ b => ⟨codecs', b⟩)
  exact ⟨same, by rw [h.ordered, k.ordered, same]⟩

/-- Independent chunk witnesses in every group suffice to assemble a unique
ordered observation. No row or page reader result is required. -/
theorem CodecOrdered.assemble
    (declared : snapshot.metadata.numRows = (snapshot.metadata.rowGroups.map (·.numRows)).sum ∧
      ∀ group ∈ snapshot.metadata.rowGroups, 0 ≤ group.numRows)
    (chunks : ∀ g ∈ snapshot.metadata.rowGroups, ∃ vs, CodecChunks codecs framing leaves g vs) :
    ∃! parts, CodecOrdered codecs framing leaves parts parts.flatten := by
  obtain ⟨ps, ok⟩ := Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.parts
    chunks (fun _ _ h => h.assemble.imp fun _ k => k.1)
  have h : CodecOrdered codecs framing leaves ps ps.flatten := ⟨declared, ok, rfl⟩
  exact ⟨ps, h, fun _ k => (k.unique h).1⟩

end Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk
