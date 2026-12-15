module

public import Silmaril.Formats.Feather.V2.ListViewInt32.Defs
import Silmaril.Proofs.Formats.Feather.V2.ListViewInt32.Schema
import Silmaril.Proofs.Formats.Feather.V2.ListViewInt32.Rows
import Silmaril.Proofs.Formats.Feather.V2.ListViewInt32.Record

/-! Exact positional readback of one bounded nullable ListView<Int32>
schema and uncompressed record. The native result keeps the original
views and physical child slots as well as the expanded logical rows. -/

public section

namespace Silmaril.Formats.Feather.V2.ListViewInt32

open Arrow hiding Field Row Limits readRows
open Arrow.ListInt32.Stream (Limits)

/-- Bind the two names and nullable types to the original schema. -/
theorem schema_eq {limits : Arrow.Limits} {s : KBytes} {f : Field} (h : SchemaBytes limits s f) :
    readSchema limits s = .ok f :=
  Proofs.Formats.Feather.V2.ListViewInt32.schema_eq h

variable {body : KBytes} {l : Layout} {out : Decoded}

/-- Count every physical child slot, even outside all views. -/
theorem spans (w : RowsAt l body out) :
    out.rows.length = l.parent.length ∧ out.views.length = l.parent.length ∧
    out.children.length = l.child.length ∧
    4 * l.child.length ≤ (Body.sliceBuffer body l.values).len :=
  Proofs.Formats.Feather.V2.ListViewInt32.spans w

/-- Each physical slot binds its validity and complete signed little-endian word. -/
theorem child (w : RowsAt l body out) {i : Nat} {x : Option Int32}
    (pos : out.children[i]? = some x) :
    Body.CellWire (l.column body) i (x.map Value.int32) :=
  Proofs.Formats.Feather.V2.ListViewInt32.child w pos

/-- Original ordinal, range and nullable list. No partition or offset ordering is assumed. -/
theorem selected (w : RowsAt l body out) {i : Nat} {v : View}
    (pos : out.views[i]? = some v) :
    ViewAt (Body.sliceBuffer body l.validity) (Body.sliceBuffer body l.offsets)
      (Body.sliceBuffer body l.sizes) l.child.length i v ∧
    out.rows[i]? = some (logical out.children v) :=
  Proofs.Formats.Feather.V2.ListViewInt32.selected w pos

/-- The preflight charge counts exactly the returned child slots, with multiplicity. -/
theorem charge (w : RowsAt l body out) :
    materialized out.rows = visible out.views :=
  Proofs.Formats.Feather.V2.ListViewInt32.charge w

variable {limits : Limits} {input : KBytes} {offset size length : Nat} {layout : Layout}

/-- The independent record metadata and padded body select original bytes. -/
theorem frame_exact (w : FrameAt limits input offset size length layout) :
    readEnvelope limits.ipc input offset = .ok (.metadata size) ∧
    (input.slice (offset + 8) size).toList = (input.toList.drop (offset + 8)).take size ∧
    (input.slice (offset + 8 + size) length).len = length ∧
    (input.slice (offset + 8 + size) length).toList =
      (input.toList.drop (offset + 8 + size)).take length :=
  Proofs.Formats.Feather.V2.ListViewInt32.frame_exact w

/-- Acceptance under independent framing and metadata, with three separate limits. -/
theorem record_iff (w : FrameAt limits input offset size length layout)
    (available : Nat) (f : Field) (parents children : Nat) (batch : Batch) :
    readRecord limits available f input parents children offset = .ok batch ↔
      parents + layout.parent.length ≤ limits.totalRows ∧
      children + layout.child.length ≤ limits.totalChildren ∧
      (visible batch.decoded.views ≤ available ∧
        RowsAt layout (input.slice (offset + 8 + size) length) batch.decoded) ∧
      batch = ⟨f, offset, size, length, layout.child.length, batch.decoded⟩ :=
  Proofs.Formats.Feather.V2.ListViewInt32.record_iff w available f parents children batch

/-- Refuse an oversized expansion from the original ranges alone, without child decoding. -/
theorem visible_limit (w : FrameAt limits input offset size length layout)
    {vs : List View} (h : ViewsAt layout (input.slice (offset + 8 + size) length) vs)
    (available : Nat) (f : Field) (parents children : Nat)
    (pc : parents + layout.parent.length ≤ limits.totalRows)
    (cc : children + layout.child.length ≤ limits.totalChildren) (short : available < visible vs) :
    readRecord limits available f input parents children offset = .error .childLimit :=
  Proofs.Formats.Feather.V2.ListViewInt32.visible_limit w h available f parents children pc cc short

/-- Read a schema and one record from the same original carrier. -/
theorem readback {start schemaSize available : Nat} {f : Field} {out : Decoded}
    (env : EnvelopeWire limits.ipc input.toList start (.metadata schemaSize))
    (sch : SchemaBytes limits.ipc (input.slice (start + 8) schemaSize) f)
    (w : FrameAt limits input offset size length layout)
    (slots : RowsAt layout (input.slice (offset + 8 + size) length) out)
    {parents children : Nat} (pc : parents + out.rows.length ≤ limits.totalRows)
    (cc : children + layout.child.length ≤ limits.totalChildren)
    (mc : materialized out.rows ≤ available) :
    readEnvelope limits.ipc input start = .ok (.metadata schemaSize) ∧
    readSchema limits.ipc (input.slice (start + 8) schemaSize) = .ok f ∧
    readRecord limits available f input parents children offset =
      .ok ⟨f, offset, size, length, layout.child.length, out⟩ :=
  Proofs.Formats.Feather.V2.ListViewInt32.readback env sch w slots pc cc mc

end Silmaril.Formats.Feather.V2.ListViewInt32
