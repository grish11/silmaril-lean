module

public import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Compatible.Defs
public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Fixed.Defs

/-! Original Compact footer evidence for flat FIXED_LEN_BYTE_ARRAY leaves.
Each width belongs to one schema element, independently of column metadata. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.Footer.Wire.Fixed

open ThriftCompact ThriftCompact.Wire Traversal

inductive Root where
  | strict
  | compatible
  deriving DecidableEq

/-- The compatible root rule already covers omission and explicit REQUIRED.
The group guard excludes the old leaf constructor regardless of its type
parameter. A fixed leaf carries its own signed i32 field 2. -/
inductive SchemaFields (reader : Reader) (spans : List Field) : SchemaElement → Prop where
  | root {e} (group : e.physicalType = none)
      (fields : Compatible.SchemaFields (fun _ => .int32) reader spans e) : SchemaFields reader spans e
  | leaf {name : String} {width : Int} (nullable : Bool)
      (physical : FieldAt reader spans 1 .i32 (IntWire reader .i32) 7)
      (length : FieldAt reader spans 2 .i32 (IntWire reader .i32) width)
      (repetition : FieldAt reader spans 3 .i32 (IntWire reader .i32) (if nullable then 1 else 0))
      (text : FieldAt reader spans 4 .binary (TextWire reader) name)
      (noChildren : spans.filter (·.id == 5) = []) :
      SchemaFields reader spans
        ⟨some .fixedLenByteArray, some width, some (if nullable then .optional else .required), name, none⟩

/-- Typed fields of flat column metadata. Encoding and codec IDs remain
numeric. Every represented optional field is either absent or witnessed. -/
structure ColumnFields (reader : Reader) (spans : List Field)
    (m : ColumnMetadata) : Prop where
  physical : m.physicalType = .fixedLenByteArray
  typeCode : FieldAt reader spans 1 .i32 (IntWire reader .i32) 7
  encodings : FieldAt reader spans 2 .list (ListWire reader .i32 (IntWire reader .i32)) m.encodings
  path : FieldAt reader spans 3 .list (ListWire reader .binary (TextWire reader)) m.pathInSchema
  codec : FieldAt reader spans 4 .i32 (IntWire reader .i32) m.codec
  numValues : FieldAt reader spans 5 .i64 (IntWire reader .i64) m.numValues
  uncompressed : FieldAt reader spans 6 .i64 (IntWire reader .i64) m.totalUncompressedSize
  compressed : FieldAt reader spans 7 .i64 (IntWire reader .i64) m.totalCompressedSize
  dataPage : FieldAt reader spans 9 .i64 (IntWire reader .i64) m.dataPageOffset
  indexPage : OptionalFieldAt reader spans 10 .i64 (IntWire reader .i64) m.indexPageOffset
  dictionaryPage : OptionalFieldAt reader spans 11 .i64 (IntWire reader .i64) m.dictionaryPageOffset
  bloomOffset : OptionalFieldAt reader spans 14 .i64 (IntWire reader .i64) m.bloomFilterOffset
  bloomLength : OptionalFieldAt reader spans 15 .i32 (IntWire reader .i32) m.bloomFilterLength

/-- A local, unencrypted flat ColumnChunk. The nested metadata is
indexed at its own absolute offset through its STOP. Typed projection
reopens that struct with the reader's full depth budget. -/
structure ChunkFields (reader : Reader) (spans : List Field)
    (chunk : ColumnChunk) : Prop where
  plaintext : ∀ f ∈ spans, f.id ≠ 8 ∧ f.id ≠ 9
  localFile : spans.filter (·.id == 1) = [] ∨ FieldAt reader spans 1 .binary (TextWire reader) ""
  fileOffset : FieldAt reader spans 2 .i64 (IntWire reader .i64) chunk.fileOffset
  metadata : ∃ start bytes suffix depth inner,
    spans.filter (·.id == 3) = [⟨3, .payload .struct, start, start + bytes.length⟩] ∧
    reader.source.toList.drop start = bytes ++ suffix ∧ reader.limits.maxDepth = depth + 1 ∧
    IndexedFieldsWire reader.mode reader.limits depth 0 start bytes inner ∧
    inner.length ≤ reader.limits.maxStructFields ∧ ColumnFields reader inner chunk.metadata
  offsetIndexOffset : OptionalFieldAt reader spans 4 .i64 (IntWire reader .i64) chunk.offsetIndexOffset
  offsetIndexLength : OptionalFieldAt reader spans 5 .i32 (IntWire reader .i32) chunk.offsetIndexLength
  columnIndexOffset : OptionalFieldAt reader spans 6 .i64 (IntWire reader .i64) chunk.columnIndexOffset
  columnIndexLength : OptionalFieldAt reader spans 7 .i32 (IntWire reader .i32) chunk.columnIndexLength

/-- The represented RowGroup fields for local, unencrypted flat chunks.
Counts, sizes and offsets are the signed values projected by the reader. -/
structure GroupFields (reader : Reader) (spans : List Field)
    (group : RowGroup) : Prop where
  columns : ∃ start stop, spans.filter (·.id == 1) = [⟨1, .payload .list, start, stop⟩] ∧
    StructListWire reader (ChunkFields reader) start stop group.columns
  totalByteSize : FieldAt reader spans 2 .i64 (IntWire reader .i64) group.totalByteSize
  numRows : FieldAt reader spans 3 .i64 (IntWire reader .i64) group.numRows
  fileOffset : OptionalFieldAt reader spans 5 .i64 (IntWire reader .i64) group.fileOffset
  totalCompressedSize : OptionalFieldAt reader spans 6 .i64 (IntWire reader .i64) group.totalCompressedSize

structure FileFields (reader : Reader) (spans : List Field)
    (m : Metadata) : Prop where
  plaintext : ∀ f ∈ spans, f.id ≠ 8 ∧ f.id ≠ 9
  version : FieldAt reader spans 1 .i32 (IntWire reader .i32) m.version
  schema : ∃ start stop, spans.filter (·.id == 2) = [⟨2, .payload .list, start, stop⟩] ∧
    StructListWire reader (SchemaFields reader) start stop m.schema
  numRows : FieldAt reader spans 3 .i64 (IntWire reader .i64) m.numRows
  rowGroups : ∃ start stop, spans.filter (·.id == 4) = [⟨4, .payload .list, start, stop⟩] ∧
    StructListWire reader (GroupFields reader) start stop m.rowGroups
  createdBy : OptionalFieldAt reader spans 6 .binary (TextWire reader) m.createdBy

/-- Independent evidence for one headerless FileMetaData struct through
STOP. Bytes after `stop` may remain in the source. Semantic validation
of the declared schema, counts and extents is separate. -/
def MetadataWire (r : Root) (reader : Reader) (start stop : Nat) (m : Metadata) : Prop :=
  (r = .strict → m.schema.head?.bind (·.repetition) = none) ∧
  ∃ depth bytes suffix spans,
    reader.limits.maxDepth = depth + 1 ∧
    IndexedFieldsWire reader.mode reader.limits depth 0 start bytes spans ∧
    spans.length ≤ reader.limits.maxStructFields ∧
    reader.source.toList.drop start = bytes ++ suffix ∧ stop = start + bytes.length ∧
    FileFields reader spans m

/-- Flat semantic admission. Different leaves may have different widths. -/
def Flat (schema : List SchemaElement) : Prop :=
  ∃ root leaves, schema = root :: leaves ∧ root.physicalType = none ∧ root.typeLength = none ∧
    (root.repetition = none ∨ root.repetition = some .required) ∧
    root.numChildren = some (leaves.length : Int) ∧ 0 < leaves.length ∧
    (leaves.map (·.name)).Nodup ∧ ∀ e ∈ leaves, ∃ layout width, ByteStreamSplitPage.V2Fixed.Leaf e layout width

structure Valid (start depth : Nat) (m : Metadata) : Prop where
  version : m.version = 1 ∨ m.version = 2
  depthFits : 1 < depth
  schema : Flat m.schema
  rows : m.numRows = (m.rowGroups.map (·.numRows)).sum
  groups : ∀ g ∈ m.rowGroups, 0 ≤ g.numRows ∧ 0 ≤ g.totalByteSize ∧
    g.columns.map (fun c => (c.metadata.pathInSchema, c.metadata.physicalType)) =
      m.schema.tail.map (fun e => ([e.name], PhysicalType.fixedLenByteArray)) ∧
    ∀ c ∈ g.columns, ColumnBounds start c

/-- Original file envelope, typed Compact fields and semantic conditions.
No page evidence or reader result is required. -/
structure Source (l : Snapshot.Limits) (r : Root := .strict) where
  bytes : Bytes
  footer : Span
  metadata : Metadata
  framed : Framed l.footer.maxFooterBytes bytes footer
  wire : MetadataWire r
    ⟨fileBytes bytes footer.start footer.stop, l.footer.compact, l.footer.varintMode⟩
    0 (footerLength bytes) metadata
  valid : Valid footer.start l.maxSchemaDepth metadata

/-- Additional declarations for the dictionary-free codec-0 tag-9 profile.
These conditions do not certify that the pages match the declarations. -/
structure Split (g : RowGroup) (m : ColumnMetadata) : Prop where
  count : m.numValues = g.numRows
  codec : m.codec = 0
  declared : 9 ∈ m.encodings
  tags : ∀ t ∈ m.encodings, t = 9 ∨ t = 3
  dictionary : m.dictionaryPageOffset = none
  index : m.indexPageOffset = none

end Silmaril.Formats.Parquet.Footer.Wire.Fixed
