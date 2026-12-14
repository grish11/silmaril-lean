module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Bytes.Codec.Defs

/-! One checked group with a required and then an optional V2 PLAIN INT32 leaf. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.MixedPair

/-- Footer order determines column order. The two source spans may occur
in either physical order. Repetition is enforced by each schema binding. -/
structure Chunks {snapshot : Snapshot.Checked} {x y : String} (framing : Page.Limits)
    (xCol : Binding snapshot ⟨x, .int32, .required⟩) (yCol : Binding snapshot ⟨y, .int32, .optional⟩)
    (group : Footer.RowGroup) (kx ky : RequiredChunk.ChunkCodec)
    (xs : List Int32) (ys : List (Option Int32)) : Prop where
  distinct : x ≠ y
  schema : ∃ root leaves, snapshot.metadata.schema = root :: leaves ∧
    root.numChildren = some 2 ∧ leaves.length = 2
  ordinals : xCol.columnOrdinal = 0 ∧ yCol.columnOrdinal = 1
  groups : snapshot.metadata.rowGroups = [group]
  groupAt : snapshot.groupAt 0 = some group
  nonnegative : 0 ≤ group.numRows
  fileRows : snapshot.metadata.numRows = group.numRows
  columns : ∃ cx cy sx sy, group.columns = [cx, cy] ∧
    RequiredChunk.CodecChunk kx framing xCol group cx sx (xs.map some) ∧
    OptionalChunk.CodecChunk ky framing yCol group cy sy ys ∧
    (sx.stop ≤ sy.start ∨ sy.stop ≤ sx.start)

/-- The complete row projections must witness the two source chunks.
The first cell is always present. The second retains its nulls. -/
def Rows (framing : Page.Limits) (snapshot : Snapshot.Checked) (x y : String)
    (rows : List (Int32 × Option Int32)) : Prop :=
  ∃ xCol : Binding snapshot ⟨x, .int32, .required⟩, ∃ yCol : Binding snapshot ⟨y, .int32, .optional⟩,
    ∃ g kx ky, Chunks framing xCol yCol g kx ky (rows.map Prod.fst) (rows.map Prod.snd)

end Silmaril.Formats.Parquet.FlatColumn.Expanded.MixedPair
