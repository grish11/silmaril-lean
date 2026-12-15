module

public import Silmaril.Formats.Feather.V2.MapInt32.Defs
import Silmaril.Proofs.Formats.Feather.V2.MapInt32.Schema
import Silmaril.Proofs.Formats.Feather.V2.MapInt32.Rows
import Silmaril.Proofs.Formats.Feather.V2.MapInt32.Record

/-! The [List layout](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L541-L556)
permits nonempty segments under null parents. This bounded reader
requires exactly n + 1 signed offsets from zero through the entry
count and equal physical lengths for the [Struct](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L768-L785)
and both leaves. It preserves ordered pairs, including duplicates.
The laws establish physical readback. They do not certify key uniqueness
or the truth of keysSorted. -/

public section

namespace Silmaril.Formats.Feather.V2.MapInt32

open Arrow hiding Field Row Limits readRows
open Arrow.ListInt32.Stream (Limits)

/-- Both nested positions, all four labels and the normalized sorting flag. -/
theorem schema_eq {limits : Arrow.Limits} {s : KBytes} {f : Field} (h : SchemaBytes limits s f) :
    readSchema limits s = .ok f :=
  Proofs.Formats.Feather.V2.MapInt32.schema_eq h

variable {bits offsets body : KBytes} {l : Layout} {rows : List Row}

/-- Exact bounded physical and logical payload conditions. -/
theorem rows_iff : readRows l body = .ok rows ↔ RowsAt l body rows :=
  Proofs.Formats.Feather.V2.MapInt32.rows_iff

/-- Both leaves cover all entries, including those hidden by null parents. -/
theorem spans (w : RowsAt l body rows) :
    rows.length = l.parent.length ∧
    4 * l.entries.length ≤ (Body.sliceBuffer body l.keyData).len ∧
    4 * l.entries.length ≤ (Body.sliceBuffer body l.valueData).len ∧
    ∃ xs : List Entry, xs.length = l.entries.length ∧
      List.Forall₂ (EntryAt (Body.sliceBuffer body l.entryBits) (l.keys body) (l.values body))
        (List.range xs.length) xs ∧
      List.Forall₂ (Slot (Body.sliceBuffer body l.parentBits) (Body.sliceBuffer body l.offsets) xs)
        (List.range rows.length) rows :=
  Proofs.Formats.Feather.V2.MapInt32.spans w

/-- Both required bits are set and both signed words are present. -/
theorem words {i : Nat} {x : Entry}
    (w : EntryAt (Body.sliceBuffer body l.entryBits) (l.keys body) (l.values body) i x) :
    Body.validAt (Body.sliceBuffer body l.entryBits) i = some true ∧
    Body.validAt (Body.sliceBuffer body l.keyBits) i = some true ∧
    ∃ k v valid, (Body.sliceBuffer body l.keyData).readLE (4 * i) 4 = some k ∧
      (Body.sliceBuffer body l.valueData).readLE (4 * i) 4 = some v ∧
      Body.validAt (Body.sliceBuffer body l.valueBits) i = some valid ∧
      x = (Int32.ofNat k, if valid then some (Int32.ofNat v) else none) :=
  Proofs.Formats.Feather.V2.MapInt32.words w

/-- A present empty map has equal offsets. A null map need not. -/
theorem parent_slot {xs : List Entry} {i : Nat} {row : Row} (w : Slot bits offsets xs i row) :
    (row = none ↔ Body.validAt bits i = some false) ∧
    (row = some [] ↔ Body.validAt bits i = some true ∧
      offsets.readLE (4 * i) 4 = offsets.readLE (4 * (i + 1)) 4) :=
  Proofs.Formats.Feather.V2.MapInt32.parent_slot w

variable {limits : Limits} {input : KBytes} {offset size length : Nat} {layout : Layout}

/-- The record prefix and padded extent select the original bytes. -/
theorem frame_exact (w : FrameAt limits input offset size length layout) :
    readEnvelope limits.ipc input offset = .ok (.metadata size) ∧
    (input.slice (offset + 8) size).toList = (input.toList.drop (offset + 8)).take size ∧
    (input.slice (offset + 8 + size) length).len = length ∧
    (input.slice (offset + 8 + size) length).toList =
      (input.toList.drop (offset + 8 + size)).take length :=
  Proofs.Formats.Feather.V2.MapInt32.frame_exact w

/-- Acceptance under independent record metadata, with running row and entry limits. -/
theorem record_iff (w : FrameAt limits input offset size length layout)
    (f : Field) (parents children : Nat) (batch : Batch) :
    readRecord limits f input parents children offset = .ok batch ↔
      parents + layout.parent.length ≤ limits.totalRows ∧
      children + layout.entries.length ≤ limits.totalChildren ∧
      RowsAt layout (input.slice (offset + 8 + size) length) batch.rows ∧
      batch = ⟨f, offset, size, length, layout.entries.length, batch.rows⟩ :=
  Proofs.Formats.Feather.V2.MapInt32.record_iff w f parents children batch

/-- Read one schema and one framed record from the same original carrier. -/
theorem readback {start schemaSize : Nat} {f : Field} {rows : List Row}
    (env : EnvelopeWire limits.ipc input.toList start (.metadata schemaSize))
    (sch : SchemaBytes limits.ipc (input.slice (start + 8) schemaSize) f)
    (w : FrameAt limits input offset size length layout)
    (slots : RowsAt layout (input.slice (offset + 8 + size) length) rows)
    {parents children : Nat} (pc : parents + rows.length ≤ limits.totalRows)
    (cc : children + layout.entries.length ≤ limits.totalChildren) :
    readEnvelope limits.ipc input start = .ok (.metadata schemaSize) ∧
    readSchema limits.ipc (input.slice (start + 8) schemaSize) = .ok f ∧
    readRecord limits f input parents children offset =
      .ok ⟨f, offset, size, length, layout.entries.length, rows⟩ :=
  Proofs.Formats.Feather.V2.MapInt32.readback env sch w slots pc cc

end Silmaril.Formats.Feather.V2.MapInt32
