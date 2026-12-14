module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Codec.Defs
public import Silmaril.Semantics.Relational.Table.Organization.Defs

/-! Any positive number of distinct flat required V2 PLAIN INT32 columns. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk

/-- The entire flat schema, bound once in order. At least one leaf is
required so that chunk evidence determines the number of rows. -/
structure RequiredLeaves (snapshot : Snapshot.Checked) (names : List String) where
  nonempty : 0 < names.length
  distinct : names.Nodup
  schema : ∃ root leaves, snapshot.metadata.schema = root :: leaves ∧
    root.numChildren = some (names.length : Int) ∧ leaves.length = names.length
  binding : (i : Fin names.length) → Binding snapshot ⟨names[i.val], .int32, .required⟩
  ordinal : ∀ i, (binding i).columnOrdinal = i.val

/-- A candidate footer codec for each group and schema position.
Only assignments agreeing with every observed footer chunk are admitted. -/
abbrev ChunkCodecs (n : Nat) := Footer.RowGroup → Fin n → ChunkCodec

variable {snapshot : Snapshot.Checked} {names : List String}

/-- One independently witnessed chunk at every footer ordinal. Within a
group the spans are pairwise disjoint, in any physical order. -/
def CodecChunks (codecs : ChunkCodecs names.length) (framing : Page.Limits)
    (leaves : RequiredLeaves snapshot names) (group : Footer.RowGroup)
    (values : Fin names.length → List Int32) : Prop :=
  group.columns.length = names.length ∧ ∃ spans : Fin names.length → Footer.Span,
    (∀ i j, i ≠ j → (spans i).stop ≤ (spans j).start ∨ (spans j).stop ≤ (spans i).start) ∧
    ∀ i, ∃ column, group.columns[i.val]? = some column ∧
      CodecChunk (codecs group i) framing (leaves.binding i) group column (spans i) ((values i).map some)

abbrev Int32Columns (n : Nat) :=
  Relational.AlignedColumns (fun _ : Fin n => ()) (fun _ => Int32)

/-- Transpose complete columns within each group. Every cell is present. -/
def CodecOrderedGroup (codecs : ChunkCodecs names.length) (framing : Page.Limits)
    (leaves : RequiredLeaves snapshot names) (group : Footer.RowGroup)
    (rows : List (Fin names.length → Int32)) : Prop :=
  ∃ columns : Int32Columns names.length,
    CodecChunks codecs framing leaves group columns.values ∧ rows = columns.toRows

/-- Observe all groups in footer order, retaining their boundaries. -/
structure CodecOrdered (codecs : ChunkCodecs names.length) (framing : Page.Limits)
    (leaves : RequiredLeaves snapshot names)
    (parts : List (List (Fin names.length → Int32))) (rows : List (Fin names.length → Int32)) : Prop where
  declared : snapshot.metadata.numRows = (snapshot.metadata.rowGroups.map (·.numRows)).sum ∧
    ∀ group ∈ snapshot.metadata.rowGroups, 0 ≤ group.numRows
  groups : List.Forall₂ (CodecOrderedGroup codecs framing leaves) snapshot.metadata.rowGroups parts
  ordered : rows = parts.flatten

end Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk
