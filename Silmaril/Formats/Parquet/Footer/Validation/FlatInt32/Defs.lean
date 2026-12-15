module

public import Silmaril.Formats.Parquet.Footer.Validation.Defs
public import Silmaril.Formats.Parquet.Footer.FlatType.Defs

@[expose] public section

namespace Silmaril.Formats.Parquet.Footer

/-- A nonempty interval after the leading magic and before the footer. -/
def DataInterval (footerStart : Nat) (offset size : Int) : Prop :=
  4 ≤ offset ∧ 0 < size ∧ offset + size ≤ (footerStart : Int)

/-- An index needs both a signed offset and a length or neither. -/
def OptionalInterval (footerStart : Nat) : Option Int → Option Int → Prop
  | none, none => True
  | some offset, some size => DataInterval footerStart offset size
  | _, _ => False

/-- Strict column metadata bounds, independent of the page codec and projection.
A bloom filter without a length must have its first byte in the data area. -/
def ColumnBounds (footerStart : Nat) (c : ColumnChunk) : Prop :=
  let m := c.metadata
  let start := m.dictionaryPageOffset.getD m.dataPageOffset
  let inside := fun offset => start ≤ offset ∧ offset < start + m.totalCompressedSize
  0 ≤ m.numValues ∧ 0 ≤ m.totalUncompressedSize ∧ DataInterval footerStart start m.totalCompressedSize ∧
    inside m.dataPageOffset ∧ (∀ offset ∈ m.indexPageOffset, inside offset) ∧
    OptionalInterval footerStart c.offsetIndexOffset c.offsetIndexLength ∧
    OptionalInterval footerStart c.columnIndexOffset c.columnIndexLength ∧
    match m.bloomFilterOffset, m.bloomFilterLength with
    | some offset, none => DataInterval footerStart offset 1
    | offset, size => OptionalInterval footerStart offset size

/-- A single root with distinct, childless required or optional leaves. -/
def FlatTypedSchema (types : List String → FlatType) (schema : List SchemaElement) : Prop :=
  ∃ root leaves, schema = root :: leaves ∧ root.physicalType = none ∧ root.typeLength = none ∧
    (root.repetition = none ∨ root.repetition = some .required) ∧
    root.numChildren = some (leaves.length : Int) ∧ 0 < leaves.length ∧
    (leaves.map (·.name)).Nodup ∧ ∀ leaf ∈ leaves, leaf.physicalType = some (types [leaf.name]).physical ∧
      leaf.numChildren.getD 0 = 0 ∧ (leaf.repetition = some .required ∨ leaf.repetition = some .optional)

/-- Semantic footer conditions for the flat typed profile. Every group and
column participates, including columns outside a later request. -/
structure FlatTypedValid (types : List String → FlatType) (footerStart depth : Nat) (metadata : Metadata) : Prop where
  version : metadata.version = 1 ∨ metadata.version = 2
  depthFits : 1 < depth
  schema : FlatTypedSchema types metadata.schema
  rows : metadata.numRows = (metadata.rowGroups.map (·.numRows)).sum
  groups : ∀ g ∈ metadata.rowGroups, 0 ≤ g.numRows ∧ 0 ≤ g.totalByteSize ∧
    g.columns.map (fun c => (c.metadata.pathInSchema, c.metadata.physicalType)) =
      metadata.schema.tail.map (fun leaf => ([leaf.name], (types [leaf.name]).physical)) ∧
    ∀ c ∈ g.columns, ColumnBounds footerStart c

abbrev FlatInt32Schema := FlatTypedSchema (fun _ => .int32)
abbrev FlatInt32Valid := FlatTypedValid (fun _ => .int32)

end Silmaril.Formats.Parquet.Footer
