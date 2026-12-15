module

public import Silmaril.Formats.Feather.V2.FixedSizeListInt32.Defs
import Silmaril.Proofs.Formats.Feather.V2.FixedSizeListInt32.Schema
import Silmaril.Proofs.Formats.Feather.V2.FixedSizeListInt32.Rows
import Silmaril.Proofs.Formats.Feather.V2.FixedSizeListInt32.Record

/-! A bounded, uncompressed, little-endian V5 record. The
[fixed-size layout](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L733-L765)
reserves N children even for a null parent. No child mask or value
is prescribed by a null parent. The native profile requires exactly
rows × N child slots from index zero and admits N = 0.
The [validity descriptor](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Message.fbs#L34-L42)
remains present when an all-valid bitmap has zero bytes. -/

public section

namespace Silmaril.Formats.Feather.V2.FixedSizeListInt32

open Arrow hiding Field Row Limits readRows
open Arrow.ListInt32.Stream (Batch Row Limits)

/-- Decode both names and the signed size. Omission defaults to zero.
Under independent table geometry a negative width fails schema admission. -/
theorem schema_eq {limits : Arrow.Limits} {s : KBytes} {f : Field} (h : SchemaBytes limits s f) :
    readSchema limits s = if f.listSize < 2^31 then .ok f else .error (.malformed .flatbuffer) :=
  Proofs.Formats.Feather.V2.FixedSizeListInt32.schema_eq h

variable {width : Nat} {body : KBytes} {l : Layout} {rows : List Row}

/-- Exact node lengths, bitmap counts, ordered descriptors and child words. -/
theorem rows_iff : readRows width l body = .ok rows ↔ RowsAt width l body rows :=
  Proofs.Formats.Feather.V2.FixedSizeListInt32.rows_iff

/-- Every child word is present. Every parent owns a full fixed-width
slice of the same signed nullable sequence, regardless of either mask. -/
theorem spans (w : RowsAt width l body rows) :
    let data := Body.sliceBuffer body l.childValues
    rows.length = l.parent.length ∧ l.child.length = rows.length * width ∧
    4 * l.child.length ≤ data.len ∧
    ∃ xs : List (Option Int32), xs.length = l.child.length ∧
      List.Forall₂ (fun i x => ∃ valid word,
        Body.validAt (Body.sliceBuffer body l.childValidity) i = some valid ∧
        data.readLE (4 * i) 4 = some word ∧ x = if valid then some (Int32.ofNat word) else none)
        (List.range l.child.length) xs ∧
      List.Forall₂ (Slot width (Body.sliceBuffer body l.parentValidity) xs) (List.range rows.length) rows ∧
      ∀ i < rows.length, (xs.extract (i * width) ((i + 1) * width)).length = width :=
  Proofs.Formats.Feather.V2.FixedSizeListInt32.spans w

/-- Only a cleared parent bit hides the slice. A present zero-width slot is empty. -/
theorem parent_slot (w : RowsAt width l body rows) (i : Fin rows.length) :
    (rows[i] = none ↔ Body.validAt (Body.sliceBuffer body l.parentValidity) i.val = some false) ∧
    ∀ xs, rows[i] = some xs → xs.length = width :=
  Proofs.Formats.Feather.V2.FixedSizeListInt32.parent_slot w i

variable {limits : Limits} {input : KBytes} {offset size length : Nat} {layout : Layout}

/-- The modern prefix and padded body select precisely the original bytes. -/
theorem frame_exact (w : FrameAt limits input offset size length layout) :
    readEnvelope limits.ipc input offset = .ok (.metadata size) ∧
    (input.slice (offset + 8) size).toList = (input.toList.drop (offset + 8)).take size ∧
    (input.slice (offset + 8 + size) length).len = length ∧
    (input.slice (offset + 8 + size) length).toList =
      (input.toList.drop (offset + 8 + size)).take length :=
  Proofs.Formats.Feather.V2.FixedSizeListInt32.frame_exact w

/-- Exact payload and running budget conditions under independent V5 metadata. -/
theorem record_iff (w : FrameAt limits input offset size length layout)
    (f : Field) (parents children : Nat) (batch : Batch) :
    readRecord limits f input parents children offset = .ok batch ↔
      parents + layout.parent.length ≤ limits.totalRows ∧
      children + layout.child.length ≤ limits.totalChildren ∧
      RowsAt f.listSize layout (input.slice (offset + 8 + size) length) batch.rows ∧
      batch = ⟨offset, size, length, layout.child.length, batch.rows⟩ :=
  Proofs.Formats.Feather.V2.FixedSizeListInt32.record_iff w f parents children batch

/-- Read the original schema and one framed record, charging the full
product even when some lists are null. No file traversal is implied. -/
theorem readback {start schemaSize : Nat} {f : Field} {rows : List Row}
    (env : EnvelopeWire limits.ipc input.toList start (.metadata schemaSize))
    (sch : SchemaBytes limits.ipc (input.slice (start + 8) schemaSize) f)
    (w : FrameAt limits input offset size length layout)
    (slots : RowsAt f.listSize layout (input.slice (offset + 8 + size) length) rows)
    {parents children : Nat} (pc : parents + rows.length ≤ limits.totalRows)
    (cc : children + rows.length * f.listSize ≤ limits.totalChildren) :
    readEnvelope limits.ipc input start = .ok (.metadata schemaSize) ∧
    readSchema limits.ipc (input.slice (start + 8) schemaSize) = .ok f ∧
    readRecord limits f input parents children offset =
      .ok ⟨offset, size, length, rows.length * f.listSize, rows⟩ :=
  Proofs.Formats.Feather.V2.FixedSizeListInt32.readback env sch w slots pc cc

end Silmaril.Formats.Feather.V2.FixedSizeListInt32
