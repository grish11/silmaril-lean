module

public import Silmaril.Formats.Feather.V2.ListInt32.Defs
import Silmaril.Proofs.Formats.Feather.V2.ListInt32.Schema
import Silmaril.Proofs.Formats.Feather.V2.ListInt32.Rows
import Silmaril.Proofs.Formats.Feather.V2.ListInt32.Record

/-! Independent schema and record laws for the native IPC List reader.
The [List layout](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L541-L556)
allows a nonempty span under a null parent. This profile checks all child
storage and requires normalized endpoints and exactly one more offset
than parent slots, including for an empty record. -/

public section

namespace Silmaril.Formats.Feather.V2.ListInt32

open Arrow hiding Limits Row readRows
open Arrow.ListInt32.Stream

/-- Both field names come from the nested little-endian schema. -/
theorem read_schema {limits : Arrow.Limits} {s : KBytes} {f : Arrow.ListInt32.Field}
    (h : SchemaMessage limits s f) : Arrow.ListInt32.readSchema limits s = .ok f :=
  Proofs.Formats.Feather.V2.ListInt32.read_schema h

/-- Signed offsets remain ordered and bounded even under a cleared bit.
A set bit with equal offsets denotes a present empty list. -/
theorem row_iff {bitmap offsets : KBytes} {children : Array (Option Int32)}
    {index : Nat} {row : Row} :
    readRow bitmap offsets children index = .ok row ↔
    ∃ (valid : Bool) (lo hi : Nat),
      Body.validAt bitmap index = some valid ∧
      offsets.readLE (4 * index) 4 = some lo ∧ offsets.readLE (4 * (index + 1)) 4 = some hi ∧
      lo ≤ hi ∧ hi < 2^31 ∧ hi ≤ children.size ∧
      row = (if valid then some (children.toList.extract lo hi) else none) :=
  Proofs.Formats.Feather.V2.ListInt32.row_iff

/-- Both node null counts, bitmap extents, endpoints and all slots. -/
theorem rows_iff {layout : Layout} {body : KBytes} {rows : List Row} :
    readRows layout body = .ok rows ↔ RowsWire layout body rows :=
  Proofs.Formats.Feather.V2.ListInt32.rows_iff

/-- The same signed child sequence supplies every parent span. Even a
masked child or one hidden by a null parent occupies a complete word. -/
theorem spans {layout : Layout} {body : KBytes} {rows : List Row}
    (w : RowsWire layout body rows) :
    let data := Body.sliceBuffer body layout.childValues
    4 * layout.child.length ≤ data.len ∧
    ∃ xs : List (Option Int32), xs.length = layout.child.length ∧
      List.Forall₂ (fun i x => ∃ valid word,
        Body.validAt (Body.sliceBuffer body layout.childValidity) i = some valid ∧
        data.readLE (4 * i) 4 = some word ∧ x = if valid then some (Int32.ofNat word) else none)
        (List.range layout.child.length) xs ∧
      List.Forall₂ (RowWire (Body.sliceBuffer body layout.parentValidity)
        (Body.sliceBuffer body layout.offsets) xs.toArray) (List.range layout.parent.length) rows :=
  Proofs.Formats.Feather.V2.ListInt32.spans w

variable {limits : Limits} {input : KBytes} {offset size length : Nat} {layout : Layout}

/-- The modern prefix selects the original padded metadata and body. -/
theorem frame_exact (w : FrameAt limits input offset size length layout) :
    readEnvelope limits.ipc input offset = .ok (.metadata size) ∧
    (input.slice (offset + 8) size).toList = (input.toList.drop (offset + 8)).take size ∧
    (input.slice (offset + 8 + size) length).len = length ∧
    (input.slice (offset + 8 + size) length).toList =
      (input.toList.drop (offset + 8 + size)).take length :=
  Proofs.Formats.Feather.V2.ListInt32.frame_exact w

/-- Given independent framing and metadata, these are exactly the
remaining payload, running budget and output conditions. -/
theorem record_iff (w : FrameAt limits input offset size length layout)
    (parents children : Nat) (batch : Batch) :
    readRecord limits input parents children offset size = .ok batch ↔
      parents + layout.parent.length ≤ limits.totalRows ∧
      children + layout.child.length ≤ limits.totalChildren ∧
      RowsWire layout (input.slice (offset + 8 + size) length) batch.rows ∧
      batch = ⟨offset, size, length, layout.child.length, batch.rows⟩ :=
  Proofs.Formats.Feather.V2.ListInt32.record_iff w parents children batch

end Silmaril.Formats.Feather.V2.ListInt32
