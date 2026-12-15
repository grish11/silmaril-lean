module

public import Silmaril.Formats.Feather.V2.RunEndInt32.Defs
import all Silmaril.Formats.Feather.V2.RunEndInt32.Reader.Defs
import all Silmaril.Proofs.Formats.Feather.V2.RunEndInt32.Rows
import Silmaril.Proofs.Formats.Feather.V2.RunEndInt32.Schema
import Silmaril.Formats.Feather.V2.Temporal.Metadata.Thms
import Silmaril.Formats.Arrow.Framing.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.RunEndInt32

open Silmaril.Formats.Arrow hiding Limits Field readRows Row
open Silmaril.Formats.Arrow.ListInt32.Stream (Limits)
open Silmaril.Formats.Feather.V2.RunEndInt32

variable {limits : Limits} {input : KBytes} {offset size length : Nat} {layout : Layout}

public theorem frame_exact (w : FrameAt limits input offset size length layout) :
    readEnvelope limits.ipc input offset = .ok (.metadata size) ∧
    (input.slice (offset + 8) size).toList = (input.toList.drop (offset + 8)).take size ∧
    (input.slice (offset + 8 + size) length).len = length ∧
    (input.slice (offset + 8 + size) length).toList =
      (input.toList.drop (offset + 8 + size)).take length := by
  have env := (readEnvelope_iff _ _ _ _ w.source).mpr w.envelope
  have body := (readBody_iff ..).mpr ⟨w.aligned, w.padded, w.bound, w.inside, rfl⟩
  exact ⟨env, metadata_exact w.source env, body_exact w.source body⟩

public theorem row_limit (w : FrameAt limits input offset size length layout)
    (f : Field) (parents children : Nat) (short : limits.totalRows < parents + layout.parent.length) :
    readRecord limits f input parents children offset = .error .rowLimit := by
  have msg := Silmaril.Formats.Feather.V2.Temporal.Metadata.read_record w.metadata
  have shape : layoutOf (record layout) = .ok layout := by
    simp [record, Layout.buffers, layoutOf]
  simp only [readRecord, w.source, Bool.not_true, Bool.false_eq_true, ↓reduceIte, (frame_exact w).1,
    msg, shape, Except.mapError, bind, Except.bind]
  simp [record, short]
  rfl

public theorem record_iff (w : FrameAt limits input offset size length layout)
    (f : Field) (parents children : Nat) (batch : Batch) :
    readRecord limits f input parents children offset = .ok batch ↔
      parents + layout.parent.length ≤ limits.totalRows ∧
      children + layout.childCount ≤ limits.totalChildren ∧
      RowsAt layout (input.slice (offset + 8 + size) length) batch.decoded ∧
      batch = ⟨f, offset, size, length, layout.childCount, batch.decoded⟩ := by
  have msg := Silmaril.Formats.Feather.V2.Temporal.Metadata.read_record w.metadata
  have body := (readBody_iff ..).mpr ⟨w.aligned, w.padded, w.bound, w.inside, rfl⟩
  have shape : layoutOf (record layout) = .ok layout := by
    simp [record, Layout.buffers, layoutOf]
  simp only [readRecord, w.source, Bool.not_true, Bool.false_eq_true, ↓reduceIte, (frame_exact w).1,
    msg, shape, Except.mapError, bind, Except.bind]
  by_cases p : parents + layout.parent.length ≤ limits.totalRows
  · by_cases c : children + layout.childCount ≤ limits.totalChildren
    · simp only [record, Nat.not_lt.mpr p, Nat.not_lt.mpr c, ↓reduceIte,
        body, p, c, true_and, ← rows_iff]
      cases h : readRows layout (input.slice (offset + 8 + size) length) with
      | error e => simp
      | ok xs => cases batch; simp [pure, Except.pure, eq_comm, and_comm, and_left_comm]
    · simp [record, p, c, Nat.not_lt.mpr p, Nat.lt_of_not_ge c]
  · simp [record, p, Nat.lt_of_not_ge p]

public theorem readback {start schemaSize : Nat} {f : Field} {out : Decoded}
    (env : EnvelopeWire limits.ipc input.toList start (.metadata schemaSize))
    (sch : SchemaBytes limits.ipc (input.slice (start + 8) schemaSize) f)
    (w : FrameAt limits input offset size length layout)
    (slots : RowsAt layout (input.slice (offset + 8 + size) length) out)
    {parents children : Nat} (pc : parents + out.rows.length ≤ limits.totalRows)
    (cc : children + layout.childCount ≤ limits.totalChildren) :
    readEnvelope limits.ipc input start = .ok (.metadata schemaSize) ∧
    readSchema limits.ipc (input.slice (start + 8) schemaSize) = .ok f ∧
    readRecord limits f input parents children offset =
      .ok ⟨f, offset, size, length, layout.childCount, out⟩ := by
  refine ⟨(readEnvelope_iff _ _ _ _ w.source).mpr env, schema_eq sch, ?_⟩
  exact (record_iff w f parents children _).mpr ⟨(spans slots).1 ▸ pc, cc, slots, rfl⟩

end Silmaril.Proofs.Formats.Feather.V2.RunEndInt32
