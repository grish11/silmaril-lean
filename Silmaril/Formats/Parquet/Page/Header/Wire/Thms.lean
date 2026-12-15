module

public import Silmaril.Formats.Parquet.Page.Header.Wire.Defs
import Silmaril.Proofs.Formats.Parquet.Page.Header.Wire

/-! The checked header reader agrees with the declarative V2 and dictionary header bytes. -/

public section

namespace Silmaril.Formats.Parquet.Page.HeaderWire

/-- On bytes in the relation, followed by anything, `readHeaderPrefix` consumes
exactly the header bytes and returns the related header. -/
theorem readHeaderPrefix_wire {limits : HeaderLimits} {bytes rest : List UInt8}
    {header : Header} (wire : HeaderV2Wire limits bytes header) :
    readHeaderPrefix limits (Bytes.ofList (bytes ++ rest)) = .ok (header, bytes.length) :=
  Proofs.Formats.Parquet.Page.HeaderWire.readHeaderPrefix_wire wire

/-- A window starts with at most one related header: its bytes and its typed
projection are both determined. -/
theorem HeaderV2Wire.unique {limits : HeaderLimits} {bytes bytes' rest rest' : List UInt8}
    {header header' : Header} (wire : HeaderV2Wire limits bytes header)
    (wire' : HeaderV2Wire limits bytes' header') (same : bytes ++ rest = bytes' ++ rest') :
    bytes = bytes' ∧ header = header' :=
  Proofs.Formats.Parquet.Page.HeaderWire.wire_unique wire wire' same

/-- A PLAIN dictionary header consumes exactly its own bytes, for any suffix. -/
theorem readHeaderPrefix_dictionary {limits : HeaderLimits} {bytes rest : List UInt8}
    {header : Header} (wire : DictionaryWire limits bytes header) :
    readHeaderPrefix limits (Bytes.ofList (bytes ++ rest)) = .ok (header, bytes.length) :=
  Proofs.Formats.Parquet.Page.HeaderWire.readHeaderPrefix_dictionary wire

end Silmaril.Formats.Parquet.Page.HeaderWire
