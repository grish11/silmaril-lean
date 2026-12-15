module

public import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Defs
import Silmaril.Proofs.Formats.Parquet.Footer.Metadata.Wire

public section

namespace Silmaril.Formats.Parquet.Footer.Wire

open ThriftCompact ThriftCompact.Wire Traversal

variable {reader : Reader} {bytes suffix : List UInt8} {offset : Nat}

/-- A bounded length-prefixed UTF-8 encoding recovers the exact string. -/
theorem readString_wire {text : String} (wire : TextWire reader bytes text)
    (at_ : reader.source.toList.drop offset = bytes ++ suffix) :
    readString reader.mode reader.limits.maxBinaryBytes reader.source offset =
      .ok (text, offset + bytes.length) :=
  Proofs.Formats.Parquet.Footer.Wire.readString_wire wire at_

/-- The actual path callback consumes the collection header and all encoded
strings in order, including empty strings. -/
theorem readPath_wire {path : List String}
    (wire : ListWire reader .binary (TextWire reader) bytes path)
    (at_ : reader.source.toList.drop offset = bytes ++ suffix) :
    readPath reader offset = .ok (path, offset + bytes.length) :=
  Proofs.Formats.Parquet.Footer.Wire.readPath_wire wire at_

/-- Independent structural and typed field witnesses for an INT32 column
suffice to project the complete metadata and consume its STOP. -/
theorem readColumnMetadata_wire {depth : Nat} {spans : List Field} {m : ColumnMetadata}
    (nesting : reader.limits.maxDepth = depth + 1)
    (index : IndexedFieldsWire reader.mode reader.limits depth 0 offset bytes spans)
    (count : spans.length ≤ reader.limits.maxStructFields)
    (at_ : reader.source.toList.drop offset = bytes ++ suffix)
    (fields : Int32ColumnFields reader spans m) :
    readColumnMetadata reader offset = .ok (m, offset + bytes.length) :=
  Proofs.Formats.Parquet.Footer.Wire.readColumnMetadata_wire nesting index count at_ fields

/-- The actual ColumnChunk callback returns the declared local INT32 chunk
and advances past its STOP, including the entire nested metadata span. -/
theorem readColumnChunk_wire {depth : Nat} {spans : List Field} {chunk : ColumnChunk}
    (nesting : reader.limits.maxDepth = depth + 1)
    (index : IndexedFieldsWire reader.mode reader.limits depth 0 offset bytes spans)
    (count : spans.length ≤ reader.limits.maxStructFields)
    (at_ : reader.source.toList.drop offset = bytes ++ suffix)
    (fields : Int32ChunkFields reader spans chunk) :
    readColumnChunk reader offset = .ok (chunk, offset + bytes.length) :=
  Proofs.Formats.Parquet.Footer.Wire.readColumnChunk_wire nesting index count at_ fields

/-- The typed column list of a row group preserves the declared chunk order
and stops immediately after the last chunk (or the empty list header). -/
theorem readColumnChunks_wire {header : List UInt8} {indices : List (List Field)}
    {chunks : List ColumnChunk}
    (head : CollectionHeaderWire reader.mode .struct header indices.length)
    (count : indices.length ≤ reader.limits.maxCollectionSize)
    (index : IndexedStructsWire reader.mode reader.limits reader.limits.maxDepth
      (offset + header.length) bytes indices)
    (fields : List.Forall₂ (Int32ChunkFields reader) indices chunks)
    (at_ : reader.source.toList.drop offset = header ++ bytes ++ suffix) :
    readColumnChunks reader offset = .ok (chunks, offset + header.length + bytes.length) :=
  Proofs.Formats.Parquet.Footer.Wire.readColumnChunks_wire head count index fields at_

/-- The actual RowGroup callback returns the complete witnessed record
and the cursor after its STOP. This projects signed metadata fields. -/
theorem readRowGroup_wire {depth : Nat} {spans : List Field} {group : RowGroup}
    (nesting : reader.limits.maxDepth = depth + 1)
    (index : IndexedFieldsWire reader.mode reader.limits depth 0 offset bytes spans)
    (count : spans.length ≤ reader.limits.maxStructFields)
    (at_ : reader.source.toList.drop offset = bytes ++ suffix)
    (fields : Int32GroupFields reader spans group) :
    readRowGroup reader offset = .ok (group, offset + bytes.length) :=
  Proofs.Formats.Parquet.Footer.Wire.readRowGroup_wire nesting index count at_ fields

/-- The typed list callback used by FileMetaData preserves the witnessed
order of row groups and consumes exactly the declared list span. -/
theorem readRowGroups_wire {stop : Nat} {groups : List RowGroup}
    (wire : StructListWire reader (Int32GroupFields reader) offset stop groups) :
    readRowGroups reader offset = .ok (groups, stop) :=
  Proofs.Formats.Parquet.Footer.Wire.readRowGroups_wire wire

/-- Typed projection of a witnessed root or required/optional INT32 leaf
consumes its entire indexed struct, including STOP. -/
theorem readSchemaElement_wire {depth : Nat} {spans : List Field} {element : SchemaElement}
    (nesting : reader.limits.maxDepth = depth + 1)
    (index : IndexedFieldsWire reader.mode reader.limits depth 0 offset bytes spans)
    (count : spans.length ≤ reader.limits.maxStructFields)
    (at_ : reader.source.toList.drop offset = bytes ++ suffix)
    (fields : Int32SchemaFields reader spans element) :
    readSchemaElement reader offset = .ok (element, offset + bytes.length) :=
  Proofs.Formats.Parquet.Footer.Wire.readSchemaElement_wire nesting index count at_ fields

/-- The schema list callback returns the declared elements in wire order
at the exact end of the list. Schema validation is separate. -/
theorem readSchema_wire {stop : Nat} {schema : List SchemaElement}
    (wire : StructListWire reader (Int32SchemaFields reader) offset stop schema) :
    readSchema reader offset = .ok (schema, stop) :=
  Proofs.Formats.Parquet.Footer.Wire.readSchema_wire wire

/-- The plaintext FileMetaData reader returns the complete witnessed
record and the first cursor after STOP, even in a larger input. -/
theorem readMetadataPrefix_wire {stop : Nat} {m : Metadata}
    (wire : Int32MetadataWire reader offset stop m) :
    readMetadataPrefix reader offset = .ok (m, stop) :=
  Proofs.Formats.Parquet.Footer.Wire.readMetadataPrefix_wire wire

/-- Independent Compact spans for a mix of physical tags 1 and 6
give the exact plaintext FileMetaData and cursor after STOP. -/
theorem readMetadataPrefix_flat {types : List String → FlatType} {stop : Nat} {m : Metadata}
    (wire : FlatMetadataWire types reader offset stop m) :
    readMetadataPrefix reader offset = .ok (m, stop) :=
  Proofs.Formats.Parquet.Footer.Wire.readMetadataPrefix_wire wire

end Silmaril.Formats.Parquet.Footer.Wire
