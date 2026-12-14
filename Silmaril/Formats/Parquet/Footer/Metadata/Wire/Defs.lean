module

public import Silmaril.Formats.Parquet.Footer.Metadata.Defs
public import Silmaril.Formats.ThriftCompact.Wire.Indexed.Defs
import all Silmaril.Formats.Parquet.Footer.Metadata.Defs

namespace Silmaril.Formats.Parquet.Footer.Wire

open ThriftCompact ThriftCompact.Wire Traversal

/-- The path callback used for field 3 of ColumnMetaData. -/
public def readPath (reader : Reader) (offset : Nat) : Except MetadataError (List String × Nat) :=
  Footer.list reader .binary (Footer.string reader) offset

/-- The actual struct reader used for field 3 of ColumnChunk. -/
public def readColumnMetadata (reader : Reader) (offset : Nat) : Except MetadataError (ColumnMetadata × Nat) :=
  Footer.columnMetadata reader offset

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

/-- Typed fields of an INT32 ColumnMetaData. Encoding and codec IDs remain
numeric. Every represented optional field is either absent or witnessed. -/
structure Int32ColumnFields (reader : Reader) (spans : List Field) (m : ColumnMetadata) : Prop where
  physical : m.physicalType = .int32
  typeCode : FieldAt reader spans 1 .i32 (IntWire reader .i32) 1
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

end
end Silmaril.Formats.Parquet.Footer.Wire
