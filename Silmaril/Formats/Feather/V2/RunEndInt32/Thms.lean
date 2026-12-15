module

public import Silmaril.Formats.Feather.V2.RunEndInt32.Defs
import Silmaril.Proofs.Formats.Feather.V2.RunEndInt32.Schema
import Silmaril.Proofs.Formats.Feather.V2.RunEndInt32.Rows
import Silmaril.Proofs.Formats.Feather.V2.RunEndInt32.Record

/-! Read one bounded little-endian uncompressed V5 run-end encoded
record. Physical ordinals index both complete child arrays. Logical
ordinals index the unsliced expansion. In particular, a null run
contributes its full interval to the row budget. -/

public section

namespace Silmaril.Formats.Feather.V2.RunEndInt32

open Arrow hiding Field Row Limits readRows
open Arrow.ListInt32.Stream (Limits)

/-- Bind the parent name and both standard child roles to the original schema. -/
theorem schema_eq {limits : Arrow.Limits} {s : KBytes} {f : Field} (h : SchemaBytes limits s f) :
    readSchema limits s = .ok f :=
  Proofs.Formats.Feather.V2.RunEndInt32.schema_eq h

variable {body : KBytes} {l : Layout} {runs : List Run} {out : Decoded}

/-- Physical runs are unique even before validating their ends. -/
theorem RunsAt.unique {other : List Run} (a : RunsAt l body runs) (b : RunsAt l body other) :
    runs = other :=
  Proofs.Formats.Feather.V2.RunEndInt32.unique a b

/-- The original signed end and nullable value share a physical ordinal. -/
theorem physical (w : RunsAt l body runs) {i : Nat} {r : Run} (pos : runs[i]? = some r) :
    Body.CellWire (l.endColumn body) i (some (.int32 r.stop)) ∧
    Body.CellWire (l.valueColumn body) i (r.value.map Value.int32) :=
  Proofs.Formats.Feather.V2.RunEndInt32.physical w pos

/-- Both full word spans count, including null-valued runs. -/
theorem spans (w : RowsAt l body out) :
    out.rows.length = l.parent.length ∧ l.parent.nullCount = 0 ∧ l.ends.nullCount = 0 ∧
      l.ends.length = out.runs.length ∧ l.values.length = out.runs.length ∧
      l.childCount = 2 * out.runs.length ∧
      4 * out.runs.length ≤ (Body.sliceBuffer body l.endData).len ∧
      4 * out.runs.length ≤ (Body.sliceBuffer body l.valueData).len :=
  Proofs.Formats.Feather.V2.RunEndInt32.spans w

/-- Signed ends increase strictly from zero to the exact logical length. -/
theorem endpoints (w : RowsAt l body out) :
    (out.runs = [] ↔ l.parent.length = 0) ∧
    (∀ r ∈ out.runs, 0 < r.stop.toInt ∧ r.endIndex ≤ l.parent.length) ∧
    out.runs.Pairwise (fun a b => a.stop.toInt < b.stop.toInt) ∧
    (∀ r, out.runs.getLast? = some r → r.endIndex = l.parent.length) :=
  Proofs.Formats.Feather.V2.RunEndInt32.endpoints w

/-- The first exclusive end above the logical ordinal supplies its value.
An out-of-range ordinal gives none. A null within a run gives some none. -/
theorem selected (w : RowsAt l body out) (i : Nat) :
    out.rows[i]? = (out.runs.find? (fun r => i < r.endIndex)).map Run.value :=
  Proofs.Formats.Feather.V2.RunEndInt32.selected w i

variable {limits : Limits} {input : KBytes} {offset size length : Nat} {layout : Layout}

/-- The record prefix and padded extent select the original bytes. -/
theorem frame_exact (w : FrameAt limits input offset size length layout) :
    readEnvelope limits.ipc input offset = .ok (.metadata size) ∧
    (input.slice (offset + 8) size).toList = (input.toList.drop (offset + 8)).take size ∧
    (input.slice (offset + 8 + size) length).len = length ∧
    (input.slice (offset + 8 + size) length).toList =
      (input.toList.drop (offset + 8 + size)).take length :=
  Proofs.Formats.Feather.V2.RunEndInt32.frame_exact w

/-- Refuse excessive logical expansion without requiring any payload evidence. -/
theorem row_limit (w : FrameAt limits input offset size length layout)
    (f : Field) (parents children : Nat) (short : limits.totalRows < parents + layout.parent.length) :
    readRecord limits f input parents children offset = .error .rowLimit :=
  Proofs.Formats.Feather.V2.RunEndInt32.row_limit w f parents children short

/-- Acceptance under independent record metadata, with running row and physical child limits. -/
theorem record_iff (w : FrameAt limits input offset size length layout)
    (f : Field) (parents children : Nat) (batch : Batch) :
    readRecord limits f input parents children offset = .ok batch ↔
      parents + layout.parent.length ≤ limits.totalRows ∧
      children + layout.childCount ≤ limits.totalChildren ∧
      RowsAt layout (input.slice (offset + 8 + size) length) batch.decoded ∧
      batch = ⟨f, offset, size, length, layout.childCount, batch.decoded⟩ :=
  Proofs.Formats.Feather.V2.RunEndInt32.record_iff w f parents children batch

/-- Read one schema and one framed record from the same original carrier. -/
theorem readback {start schemaSize : Nat} {f : Field} {out : Decoded}
    (env : EnvelopeWire limits.ipc input.toList start (.metadata schemaSize))
    (sch : SchemaBytes limits.ipc (input.slice (start + 8) schemaSize) f)
    (w : FrameAt limits input offset size length layout)
    (slots : RowsAt layout (input.slice (offset + 8 + size) length) out)
    {parents children : Nat} (pc : parents + out.rows.length ≤ limits.totalRows)
    (cc : children + layout.childCount ≤ limits.totalChildren) :
    readEnvelope limits.ipc input start = .ok (.metadata schemaSize) ∧
    readSchema limits.ipc (input.slice (start + 8) schemaSize) = .ok f ∧
    readRecord limits f input parents children offset =
      .ok ⟨f, offset, size, length, layout.childCount, out⟩ :=
  Proofs.Formats.Feather.V2.RunEndInt32.readback env sch w slots pc cc

end Silmaril.Formats.Feather.V2.RunEndInt32
