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

end Silmaril.Formats.Parquet.Footer.Wire
