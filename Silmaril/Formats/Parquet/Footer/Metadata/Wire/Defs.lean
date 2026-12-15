module

public import Silmaril.Formats.Parquet.Footer.FlatType.Defs
public import Silmaril.Formats.ThriftCompact.Wire.Indexed.Defs
public import Mathlib.Data.List.Forall2
import all Silmaril.Formats.Parquet.Footer.Metadata.Defs

namespace Silmaril.Formats.Parquet.Footer.Wire

open ThriftCompact ThriftCompact.Wire Traversal

/-- The path callback used for field 3 of ColumnMetaData. -/
public def readPath (reader : Reader) (offset : Nat) : Except MetadataError (List String × Nat) :=
  Footer.list reader .binary (Footer.string reader) offset

/-- The actual struct reader used for field 3 of ColumnChunk. -/
public def readColumnMetadata (reader : Reader) (offset : Nat) : Except MetadataError (ColumnMetadata × Nat) :=
  Footer.columnMetadata reader offset

/-- The element callback and list reader used for field 1 of RowGroup. -/
public def readColumnChunk (reader : Reader) (offset : Nat) : Except MetadataError (ColumnChunk × Nat) :=
  Footer.columnChunk reader offset

public def readColumnChunks (reader : Reader) (offset : Nat) : Except MetadataError (List ColumnChunk × Nat) :=
  Footer.list reader .struct (Footer.columnChunk reader) offset

/-- The element callback used for field 4 of FileMetaData. -/
public def readRowGroup (reader : Reader) (offset : Nat) : Except MetadataError (RowGroup × Nat) :=
  Footer.rowGroup reader offset

/-- The typed list reader for the same field. -/
public def readRowGroups (reader : Reader) (offset : Nat) : Except MetadataError (List RowGroup × Nat) :=
  Footer.list reader .struct (Footer.rowGroup reader) offset

/-- The element callback for field 2 of FileMetaData. -/
public def readSchemaElement (reader : Reader) (offset : Nat) : Except MetadataError (SchemaElement × Nat) :=
  Footer.schemaElement reader offset

/-- The ordered schema list reader for the same field. -/
public def readSchema (reader : Reader) (offset : Nat) : Except MetadataError (List SchemaElement × Nat) :=
  Footer.list reader .struct (Footer.schemaElement reader) offset

@[expose] public section

/-- Compact length prefix followed by the exact UTF-8 bytes of the text. -/
def TextWire (reader : Reader) (bytes : List UInt8) (text : String) : Prop :=
  let payload := (Bytes.mk text.toUTF8).toList
  PayloadWire reader.mode bytes (.binary payload) ∧ payload.length ≤ reader.limits.maxBinaryBytes

def IntWire (reader : Reader) (width : Width) (bytes : List UInt8) (value : Int) : Prop :=
  PayloadWire reader.mode bytes (.int width value)

/-- A typed list including its collection header and all contiguous items. -/
def ListWire {α : Type} (reader : Reader) (type : ValueType) (item : List UInt8 → α → Prop)
    (bytes : List UInt8) (values : List α) : Prop :=
  ∃ header body, bytes = header ++ body ∧ CollectionHeaderWire reader.mode type header values.length ∧
    ItemsWire item body values ∧ values.length ≤ reader.limits.maxCollectionSize

/-- Exactly one field with this ID. Its payload type and entire indexed
span agree with the independent encoding of the value at that source cursor. -/
def FieldAt {α : Type} (reader : Reader) (spans : List Field) (id : Int) (type : ValueType)
    (wire : List UInt8 → α → Prop) (value : α) : Prop :=
  ∃ start bytes suffix,
    spans.filter (·.id == id) = [⟨id, .payload type, start, start + bytes.length⟩] ∧
    reader.source.toList.drop start = bytes ++ suffix ∧ wire bytes value

def OptionalFieldAt {α : Type} (reader : Reader) (spans : List Field) (id : Int) (type : ValueType)
    (wire : List UInt8 → α → Prop) : Option α → Prop
  | none => spans.filter (·.id == id) = []
  | some value => FieldAt reader spans id type wire value

/-- A bounded Compact struct list at an absolute source span. Typed
element callbacks each index their struct with the full depth budget. -/
def StructListWire {α : Type} (reader : Reader) (typed : List Field → α → Prop)
    (start stop : Nat) (values : List α) : Prop :=
  ∃ header body suffix indices,
    CollectionHeaderWire reader.mode .struct header indices.length ∧
    indices.length ≤ reader.limits.maxCollectionSize ∧
    IndexedStructsWire reader.mode reader.limits reader.limits.maxDepth (start + header.length) body indices ∧
    List.Forall₂ typed indices values ∧ reader.source.toList.drop start = header ++ body ++ suffix ∧
    stop = start + header.length + body.length

/-- Typed fields of flat column metadata. Encoding and codec IDs remain
numeric. Every represented optional field is either absent or witnessed. -/
structure FlatColumnFields (types : List String → FlatType) (reader : Reader) (spans : List Field)
    (m : ColumnMetadata) : Prop where
  physical : m.physicalType = (types m.pathInSchema).physical
  typeCode : FieldAt reader spans 1 .i32 (IntWire reader .i32) (types m.pathInSchema).code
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
structure FlatChunkFields (types : List String → FlatType) (reader : Reader) (spans : List Field)
    (chunk : ColumnChunk) : Prop where
  plaintext : ∀ f ∈ spans, f.id ≠ 8 ∧ f.id ≠ 9
  localFile : spans.filter (·.id == 1) = [] ∨ FieldAt reader spans 1 .binary (TextWire reader) ""
  fileOffset : FieldAt reader spans 2 .i64 (IntWire reader .i64) chunk.fileOffset
  metadata : ∃ start bytes suffix depth inner,
    spans.filter (·.id == 3) = [⟨3, .payload .struct, start, start + bytes.length⟩] ∧
    reader.source.toList.drop start = bytes ++ suffix ∧ reader.limits.maxDepth = depth + 1 ∧
    IndexedFieldsWire reader.mode reader.limits depth 0 start bytes inner ∧
    inner.length ≤ reader.limits.maxStructFields ∧ FlatColumnFields types reader inner chunk.metadata
  offsetIndexOffset : OptionalFieldAt reader spans 4 .i64 (IntWire reader .i64) chunk.offsetIndexOffset
  offsetIndexLength : OptionalFieldAt reader spans 5 .i32 (IntWire reader .i32) chunk.offsetIndexLength
  columnIndexOffset : OptionalFieldAt reader spans 6 .i64 (IntWire reader .i64) chunk.columnIndexOffset
  columnIndexLength : OptionalFieldAt reader spans 7 .i32 (IntWire reader .i32) chunk.columnIndexLength

/-- The represented RowGroup fields for local, unencrypted flat chunks.
Counts, sizes and offsets are the signed values projected by the reader. -/
structure FlatGroupFields (types : List String → FlatType) (reader : Reader) (spans : List Field)
    (group : RowGroup) : Prop where
  columns : ∃ start stop, spans.filter (·.id == 1) = [⟨1, .payload .list, start, stop⟩] ∧
    StructListWire reader (FlatChunkFields types reader) start stop group.columns
  totalByteSize : FieldAt reader spans 2 .i64 (IntWire reader .i64) group.totalByteSize
  numRows : FieldAt reader spans 3 .i64 (IntWire reader .i64) group.numRows
  fileOffset : OptionalFieldAt reader spans 5 .i64 (IntWire reader .i64) group.fileOffset
  totalCompressedSize : OptionalFieldAt reader spans 6 .i64 (IntWire reader .i64) group.totalCompressedSize

/-- Element shapes in the flat profile. A root declares a signed
child count. A leaf declares its physical type and required or optional repetition.
Neither carries a type length. Schema order and child counts are validated
separately from projection. -/
inductive FlatSchemaFields (types : List String → FlatType) (reader : Reader) (spans : List Field) :
    SchemaElement → Prop where
  | root {name : String} {children : Int}
      (noType : spans.filter (·.id == 1) = []) (noLength : spans.filter (·.id == 2) = [])
      (noRepetition : spans.filter (·.id == 3) = [])
      (text : FieldAt reader spans 4 .binary (TextWire reader) name)
      (count : FieldAt reader spans 5 .i32 (IntWire reader .i32) children) :
      FlatSchemaFields types reader spans ⟨none, none, none, name, some children⟩
  | leaf {name : String} (nullable : Bool)
      (physical : FieldAt reader spans 1 .i32 (IntWire reader .i32) (types [name]).code)
      (noLength : spans.filter (·.id == 2) = [])
      (repetition : FieldAt reader spans 3 .i32 (IntWire reader .i32) (if nullable then 1 else 0))
      (text : FieldAt reader spans 4 .binary (TextWire reader) name)
      (noChildren : spans.filter (·.id == 5) = []) :
      FlatSchemaFields types reader spans
        ⟨some (types [name]).physical, none, some (if nullable then .optional else .required), name, none⟩

/-- The plaintext FileMetaData fields projected by the reader. The
schema and row-group lists each occupy their entire unique field span. -/
structure FlatFileFields (types : List String → FlatType) (reader : Reader) (spans : List Field)
    (m : Metadata) : Prop where
  plaintext : ∀ f ∈ spans, f.id ≠ 8 ∧ f.id ≠ 9
  version : FieldAt reader spans 1 .i32 (IntWire reader .i32) m.version
  schema : ∃ start stop, spans.filter (·.id == 2) = [⟨2, .payload .list, start, stop⟩] ∧
    StructListWire reader (FlatSchemaFields types reader) start stop m.schema
  numRows : FieldAt reader spans 3 .i64 (IntWire reader .i64) m.numRows
  rowGroups : ∃ start stop, spans.filter (·.id == 4) = [⟨4, .payload .list, start, stop⟩] ∧
    StructListWire reader (FlatGroupFields types reader) start stop m.rowGroups
  createdBy : OptionalFieldAt reader spans 6 .binary (TextWire reader) m.createdBy

/-- Independent evidence for one headerless FileMetaData struct through
STOP. Bytes after `stop` may remain in the source. Semantic validation
of the declared schema, counts and extents is separate. -/
def FlatMetadataWire (types : List String → FlatType) (reader : Reader) (start stop : Nat) (m : Metadata) : Prop :=
  ∃ depth bytes suffix spans,
    reader.limits.maxDepth = depth + 1 ∧
    IndexedFieldsWire reader.mode reader.limits depth 0 start bytes spans ∧
    spans.length ≤ reader.limits.maxStructFields ∧
    reader.source.toList.drop start = bytes ++ suffix ∧ stop = start + bytes.length ∧
    FlatFileFields types reader spans m

/-- The original INT32-only profile uses tag 1 at every path. -/
abbrev Int32ColumnFields := FlatColumnFields (fun _ => .int32)
abbrev Int32ChunkFields := FlatChunkFields (fun _ => .int32)
abbrev Int32GroupFields := FlatGroupFields (fun _ => .int32)
abbrev Int32SchemaFields := FlatSchemaFields (fun _ => .int32)
abbrev Int32FileFields := FlatFileFields (fun _ => .int32)
abbrev Int32MetadataWire := FlatMetadataWire (fun _ => .int32)

end
end Silmaril.Formats.Parquet.Footer.Wire
