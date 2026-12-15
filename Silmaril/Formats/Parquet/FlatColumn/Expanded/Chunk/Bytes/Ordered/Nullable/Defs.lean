module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Bytes.Codec.Defs

/-! Flat V2 PLAIN INT32 leaves of either repetition in one checked row group. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32

open RequiredChunk (ChunkCodec)

/-- A nonempty schema in footer order. Each binding checks its leaf's name,
physical type and repetition. At least one column must witness the row count. -/
structure Leaves (snapshot : Snapshot.Checked) (names : List String) where
  nonempty : 0 < names.length
  distinct : names.Nodup
  schema : ∃ root leaves, snapshot.metadata.schema = root :: leaves ∧
    root.numChildren = some (names.length : Int) ∧ leaves.length = names.length
  layout : Fin names.length → Layout
  binding : (i : Fin names.length) → Binding snapshot ⟨names[i.val], .int32, layout i⟩
  ordinal : ∀ i, (binding i).columnOrdinal = i.val

/-- Reuse all bindings of the required-only profile. -/
def Leaves.ofRequired {snapshot : Snapshot.Checked} {names : List String}
    (ls : RequiredChunk.RequiredLeaves snapshot names) : Leaves snapshot names :=
  ⟨ls.nonempty, ls.distinct, ls.schema, fun _ => .required, ls.binding, ls.ordinal⟩

/-- Use the independent chunk law for the declared repetition. Required
values enter the common observation as present slots. -/
def Column {snapshot : Snapshot.Checked} {name : String} (framing : Page.Limits)
    (group : Footer.RowGroup) (column : Footer.ColumnChunk) (span : Footer.Span)
    (codec : ChunkCodec) (slots : List (Option Int32)) :
    (layout : Layout) → Binding snapshot ⟨name, .int32, layout⟩ → Prop
  | .required, b => ∃ xs : List Int32, slots = xs.map some ∧
      RequiredChunk.CodecChunk codec framing b group column span (xs.map some)
  | .optional, b => OptionalChunk.CodecChunk codec framing b group column span slots

/-- Every footer position has a witness on the same source. Physical
order is unrestricted, but distinct chunks must have disjoint spans. -/
abbrev GroupColumns {snapshot : Snapshot.Checked} {names : List String} (framing : Page.Limits)
    (leaves : Leaves snapshot names) (group : Footer.RowGroup)
    (codecs : Fin names.length → ChunkCodec) (values : Fin names.length → List (Option Int32)) : Prop :=
  ∃ spans : Fin names.length → Footer.Span,
    (∀ i j, i ≠ j → (spans i).stop ≤ (spans j).start ∨ (spans j).stop ≤ (spans i).start) ∧
    ∀ i, ∃ c, group.columns[i.val]? = some c ∧
      Column framing group c (spans i) (codecs i) (values i) (leaves.layout i) (leaves.binding i)

/-- The local evidence shared by the singleton and footer traversal. -/
structure GroupChunks {snapshot : Snapshot.Checked} {names : List String} (framing : Page.Limits)
    (leaves : Leaves snapshot names) (group : Footer.RowGroup)
    (codecs : Fin names.length → ChunkCodec) (values : Fin names.length → List (Option Int32)) : Prop where
  width : group.columns.length = names.length
  columns : GroupColumns framing leaves group codecs values

/-- The singleton profile retains its original fields and constructor. -/
structure Chunks {snapshot : Snapshot.Checked} {names : List String} (framing : Page.Limits)
    (leaves : Leaves snapshot names) (group : Footer.RowGroup)
    (codecs : Fin names.length → ChunkCodec) (values : Fin names.length → List (Option Int32)) : Prop where
  groups : snapshot.metadata.rowGroups = [group]
  groupAt : snapshot.groupAt 0 = some group
  nonnegative : 0 ≤ group.numRows
  fileRows : snapshot.metadata.numRows = group.numRows
  width : group.columns.length = names.length
  columns : GroupColumns framing leaves group codecs values

abbrev Row (n : Nat) := Fin n → Option Int32

/-- One group's projections, before concatenation. -/
def GroupRows {snapshot : Snapshot.Checked} {names : List String} (framing : Page.Limits)
    (leaves : Leaves snapshot names) (group : Footer.RowGroup) (rows : List (Row names.length)) : Prop :=
  ∃ codecs, GroupChunks framing leaves group codecs (fun i => rows.map (· i))

/-- Each full row projection must witness the chunk at that schema position. -/
def Rows (framing : Page.Limits) (snapshot : Snapshot.Checked) (names : List String)
    (rows : List (Row names.length)) : Prop :=
  ∃ leaves : Leaves snapshot names, ∃ g codecs, Chunks framing leaves g codecs (fun i => rows.map (· i))

end Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32
