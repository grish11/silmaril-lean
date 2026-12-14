module

public import Silmaril.Formats.ThriftCompact.Wire.Indexed.Defs
import Silmaril.Proofs.Formats.ThriftCompact.Wire.Indexed

public section

namespace Silmaril.Formats.ThriftCompact.Wire

open Traversal

variable {reader : Reader} {depth offset : Nat} {bytes suffix : List UInt8} {spans : List Field}

/-- The structural reader returns exactly the independently indexed spans
in wire order and the first cursor after STOP. -/
theorem readStruct_indexed (nesting : reader.limits.maxDepth = depth + 1)
    (wire : IndexedFieldsWire reader.mode reader.limits depth 0 offset bytes spans)
    (count : spans.length ≤ reader.limits.maxStructFields)
    (at_ : reader.source.toList.drop offset = bytes ++ suffix) :
    readStruct reader offset = .ok (spans, offset + bytes.length) :=
  Proofs.Formats.ThriftCompact.Wire.Indexed.readStruct_indexed nesting wire count at_

/-- Inside a larger value, the same sequence consumes one level for the
struct and advances to the same cursor without collecting spans. -/
theorem skipStruct_indexed
    (wire : IndexedFieldsWire reader.mode reader.limits depth 0 offset bytes spans)
    (count : spans.length ≤ reader.limits.maxStructFields)
    (at_ : reader.source.toList.drop offset = bytes ++ suffix) :
    skipField reader (depth + 1) (.payload .struct) offset = .ok ((), offset + bytes.length) :=
  Proofs.Formats.ThriftCompact.Wire.Indexed.skipStruct_indexed wire count at_

end Silmaril.Formats.ThriftCompact.Wire
