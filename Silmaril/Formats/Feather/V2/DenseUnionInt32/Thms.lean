module

public import Silmaril.Formats.Feather.V2.DenseUnionInt32.Defs
import Silmaril.Proofs.Formats.Feather.V2.DenseUnionInt32.Schema
import Silmaril.Proofs.Formats.Feather.V2.DenseUnionInt32.Rows
import Silmaril.Proofs.Formats.Feather.V2.DenseUnionInt32.Record

/-! Independent [Dense Union](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L860-L889)
readback. The signed byte selects an arm by code. Its signed Int32
offset indexes that arm alone. The [V5 buffer order](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L1183-L1184)
has no parent validity bitmap. This profile requires zero parent
null count and exact selector and offset lengths. Only the active
child determines the slot's nullness. We interpret "in order /
increasing" as nondecreasing per arm, following the
[pinned validator](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/cpp/src/arrow/array/validate.cc#L368-L407).
Neither consecutive offsets nor complete use of either arm is required. -/

public section

namespace Silmaril.Formats.Feather.V2.DenseUnionInt32

open Arrow hiding Field Row Limits readRows
open Arrow.ListInt32.Stream (Limits)

/-- Three names, ordered child codes and nullable signed Int32 arms. -/
theorem schema_eq {limits : Arrow.Limits} {s : KBytes} {f : Field} (h : SchemaBytes limits s f) :
    readSchema limits s = .ok f :=
  Proofs.Formats.Feather.V2.DenseUnionInt32.schema_eq h

variable {f : Field} {ids offsets body : KBytes} {l : Layout} {rows : List Row}

/-- Lookup preserves the original code, offset and nullable value. -/
theorem select_iff (valid : f.Valid) (xs ys : List (Option Int32)) (i : Nat) (r : Row) :
    select f ids offsets xs.toArray ys.toArray i = .ok r ↔ Slot f ids offsets xs ys i r :=
  Proofs.Formats.Feather.V2.DenseUnionInt32.select_iff valid xs ys i r

/-- Exact storage, validity, counts and ordered selection on both arms. -/
theorem rows_iff : readRows f l body = .ok rows ↔ RowsAt f l body rows :=
  Proofs.Formats.Feather.V2.DenseUnionInt32.rows_iff

/-- Both arms require complete words, including every unselected or null slot. -/
theorem spans (w : RowsAt f l body rows) :
    rows.length = l.parent.length ∧ l.parent.nullCount = 0 ∧
      4 * l.left.length ≤ (Body.sliceBuffer body l.leftData).len ∧
      4 * l.right.length ≤ (Body.sliceBuffer body l.rightData).len :=
  Proofs.Formats.Feather.V2.DenseUnionInt32.spans w

/-- The original selected validity bit and signed word determine this row. -/
theorem selected (w : RowsAt f l body rows) {i : Nat} {r : Row} (pos : rows[i]? = some r) :
    (Body.sliceBuffer body l.ids).readLE i 1 = some (f.code r.arm) ∧
    (Body.sliceBuffer body l.offsets).readLE (4 * i) 4 = some r.offset ∧ r.offset < 2^31 ∧
    r.offset < (match r.arm with | .left => l.left | .right => l.right).length ∧
    Body.CellWire (l.child body r.arm) r.offset (r.value.map Value.int32) :=
  Proofs.Formats.Feather.V2.DenseUnionInt32.selected w pos

variable {limits : Limits} {input : KBytes} {offset size length : Nat} {layout : Layout}

/-- The record prefix and padded extent select the original bytes. -/
theorem frame_exact (w : FrameAt limits input offset size length layout) :
    readEnvelope limits.ipc input offset = .ok (.metadata size) ∧
    (input.slice (offset + 8) size).toList = (input.toList.drop (offset + 8)).take size ∧
    (input.slice (offset + 8 + size) length).len = length ∧
    (input.slice (offset + 8 + size) length).toList =
      (input.toList.drop (offset + 8 + size)).take length :=
  Proofs.Formats.Feather.V2.DenseUnionInt32.frame_exact w

/-- Acceptance under independent record metadata, with running row and physical child limits. -/
theorem record_iff (w : FrameAt limits input offset size length layout)
    (f : Field) (parents children : Nat) (batch : Batch) :
    readRecord limits f input parents children offset = .ok batch ↔
      parents + layout.parent.length ≤ limits.totalRows ∧
      children + layout.childCount ≤ limits.totalChildren ∧
      RowsAt f layout (input.slice (offset + 8 + size) length) batch.rows ∧
      batch = ⟨f, offset, size, length, layout.childCount, batch.rows⟩ :=
  Proofs.Formats.Feather.V2.DenseUnionInt32.record_iff w f parents children batch

/-- Read one schema and one framed record from the same original carrier. -/
theorem readback {start schemaSize : Nat} {f : Field} {rows : List Row}
    (env : EnvelopeWire limits.ipc input.toList start (.metadata schemaSize))
    (sch : SchemaBytes limits.ipc (input.slice (start + 8) schemaSize) f)
    (w : FrameAt limits input offset size length layout)
    (slots : RowsAt f layout (input.slice (offset + 8 + size) length) rows)
    {parents children : Nat} (pc : parents + rows.length ≤ limits.totalRows)
    (cc : children + layout.childCount ≤ limits.totalChildren) :
    readEnvelope limits.ipc input start = .ok (.metadata schemaSize) ∧
    readSchema limits.ipc (input.slice (start + 8) schemaSize) = .ok f ∧
    readRecord limits f input parents children offset =
      .ok ⟨f, offset, size, length, layout.childCount, rows⟩ :=
  Proofs.Formats.Feather.V2.DenseUnionInt32.readback env sch w slots pc cc

end Silmaril.Formats.Feather.V2.DenseUnionInt32
