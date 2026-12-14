module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Defs
public import Silmaril.Semantics.Relational.Table.Organization.Defs

/-! Any positive number of distinct flat required V2 PLAIN INT32 GZIP columns. -/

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

variable {snapshot : Snapshot.Checked} {names : List String}

/-- One independently witnessed chunk at every footer ordinal. Within a
group the spans are pairwise disjoint, in any physical order. -/
def GzipChunks (framing : Page.Limits) (leaves : RequiredLeaves snapshot names)
    (group : Footer.RowGroup) (values : Fin names.length → List Int32) : Prop :=
  group.columns.length = names.length ∧ ∃ spans : Fin names.length → Footer.Span,
    (∀ i j, i ≠ j → (spans i).stop ≤ (spans j).start ∨ (spans j).stop ≤ (spans i).start) ∧
    ∀ i, ∃ column, group.columns[i.val]? = some column ∧
      GzipChunk framing (leaves.binding i) group column (spans i) ((values i).map some)

abbrev Int32Columns (n : Nat) :=
  Relational.AlignedColumns (fun _ : Fin n => ()) (fun _ => Int32)

/-- Transpose complete columns within each group. Every cell is present. -/
def GzipOrderedGroup (framing : Page.Limits) (leaves : RequiredLeaves snapshot names)
    (group : Footer.RowGroup) (rows : List (Fin names.length → Int32)) : Prop :=
  ∃ columns : Int32Columns names.length,
    GzipChunks framing leaves group columns.values ∧ rows = columns.toRows

/-- Observe all groups in footer order, retaining their boundaries. -/
structure GzipOrdered (framing : Page.Limits) (leaves : RequiredLeaves snapshot names)
    (parts : List (List (Fin names.length → Int32))) (rows : List (Fin names.length → Int32)) : Prop where
  declared : snapshot.metadata.numRows = (snapshot.metadata.rowGroups.map (·.numRows)).sum ∧
    ∀ group ∈ snapshot.metadata.rowGroups, 0 ≤ group.numRows
  groups : List.Forall₂ (GzipOrderedGroup framing leaves) snapshot.metadata.rowGroups parts
  ordered : rows = parts.flatten

end Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk
