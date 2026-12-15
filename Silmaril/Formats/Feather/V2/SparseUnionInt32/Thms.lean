module

public import Silmaril.Formats.Feather.V2.SparseUnionInt32.Defs
import Silmaril.Proofs.Formats.Feather.V2.SparseUnionInt32.Schema
import Silmaril.Proofs.Formats.Feather.V2.SparseUnionInt32.Rows
import Silmaril.Proofs.Formats.Feather.V2.SparseUnionInt32.Record

/-! Independent [Sparse Union](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L933-L938)
readback. Each arm spans exactly the parent length. A
[signed selector byte](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L860-L884)
identifies the arm by code. Its validity at the same ordinal
determines nullness. The [V5 buffer order](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L1183-L1184)
has no parent bitmap or offsets. This profile requires zero parent
null count, exact selector length and full storage for both children. -/

public section

namespace Silmaril.Formats.Feather.V2.SparseUnionInt32

open Arrow hiding Field Row Limits readRows
open Arrow.ListInt32.Stream (Limits)

/-- Normalize omitted Sparse mode and ordinal IDs. Preserve all three names
and the supplied mapping when present. -/
theorem schema_eq {limits : Arrow.Limits} {s : KBytes} {f : Field} (h : SchemaBytes limits s f) :
    readSchema limits s = .ok f :=
  Proofs.Formats.Feather.V2.SparseUnionInt32.schema_eq h

variable {f : Field} {ids body : KBytes} {l : Layout} {rows : List Row}

/-- Match the original code and look up the same ordinal in the selected arm. -/
theorem select_iff (valid : f.Valid) (xs ys : List (Option Int32)) (i : Nat) (r : Row) :
    select f ids xs.toArray ys.toArray i = .ok r ↔ Slot f ids xs ys i r :=
  Proofs.Formats.Feather.V2.SparseUnionInt32.select_iff valid xs ys i r

/-- Exact storage, validity, counts and ordered selection. -/
theorem rows_iff : readRows f l body = .ok rows ↔ RowsAt f l body rows :=
  Proofs.Formats.Feather.V2.SparseUnionInt32.rows_iff

/-- Each parent charges two children. Both arrays span all rows. -/
theorem spans (w : RowsAt f l body rows) :
    rows.length = l.parent.length ∧ l.parent.nullCount = 0 ∧
      l.ids.length = rows.length ∧ l.left.length = rows.length ∧ l.right.length = rows.length ∧
      l.childCount = 2 * rows.length ∧
      4 * rows.length ≤ (Body.sliceBuffer body l.leftData).len ∧
      4 * rows.length ≤ (Body.sliceBuffer body l.rightData).len :=
  Proofs.Formats.Feather.V2.SparseUnionInt32.spans w

/-- Even the inactive arm has a validity decision and a complete signed word. -/
theorem physical (w : RowsAt f l body rows) {i : Nat} (hi : i < rows.length) (arm : Arm) :
    ∃ v : Option Int32, Body.CellWire (l.child body arm) i (v.map Value.int32) :=
  Proofs.Formats.Feather.V2.SparseUnionInt32.physical w hi arm

/-- Only the active arm supplies the nullable signed value at this ordinal. -/
theorem selected (w : RowsAt f l body rows) {i : Nat} {r : Row} (pos : rows[i]? = some r) :
    (Body.sliceBuffer body l.ids).readLE i 1 = some (f.code r.arm) ∧
    Body.CellWire (l.child body r.arm) i (r.value.map Value.int32) :=
  Proofs.Formats.Feather.V2.SparseUnionInt32.selected w pos

variable {limits : Limits} {input : KBytes} {offset size length : Nat} {layout : Layout}

/-- The record prefix and padded extent select the original bytes. -/
theorem frame_exact (w : FrameAt limits input offset size length layout) :
    readEnvelope limits.ipc input offset = .ok (.metadata size) ∧
    (input.slice (offset + 8) size).toList = (input.toList.drop (offset + 8)).take size ∧
    (input.slice (offset + 8 + size) length).len = length ∧
    (input.slice (offset + 8 + size) length).toList =
      (input.toList.drop (offset + 8 + size)).take length :=
  Proofs.Formats.Feather.V2.SparseUnionInt32.frame_exact w

/-- Acceptance under independent record metadata, with running row and physical child limits. -/
theorem record_iff (w : FrameAt limits input offset size length layout)
    (f : Field) (parents children : Nat) (batch : Batch) :
    readRecord limits f input parents children offset = .ok batch ↔
      parents + layout.parent.length ≤ limits.totalRows ∧
      children + layout.childCount ≤ limits.totalChildren ∧
      RowsAt f layout (input.slice (offset + 8 + size) length) batch.rows ∧
      batch = ⟨f, offset, size, length, layout.childCount, batch.rows⟩ :=
  Proofs.Formats.Feather.V2.SparseUnionInt32.record_iff w f parents children batch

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
  Proofs.Formats.Feather.V2.SparseUnionInt32.readback env sch w slots pc cc

end Silmaril.Formats.Feather.V2.SparseUnionInt32
