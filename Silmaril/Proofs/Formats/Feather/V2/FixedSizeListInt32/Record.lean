module

public import Silmaril.Formats.Feather.V2.FixedSizeListInt32.Defs
import Silmaril.Proofs.Formats.Feather.V2.FixedSizeListInt32.Rows
import Silmaril.Proofs.Formats.Feather.V2.FixedSizeListInt32.Schema
import Silmaril.Formats.Feather.V2.Temporal.Metadata.Thms
import Silmaril.Formats.Arrow.Framing.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.FixedSizeListInt32

open Silmaril.Formats.Arrow hiding Limits Field readRows Row
open Silmaril.Formats.Arrow.ListInt32.Stream (Limits Batch Row)
open Silmaril.Formats.Feather.V2.FixedSizeListInt32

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

public theorem record_iff (w : FrameAt limits input offset size length layout)
    (f : Field) (parents children : Nat) (batch : Batch) :
    readRecord limits f input parents children offset = .ok batch ↔
      parents + layout.parent.length ≤ limits.totalRows ∧
      children + layout.child.length ≤ limits.totalChildren ∧
      RowsAt f.listSize layout (input.slice (offset + 8 + size) length) batch.rows ∧
      batch = ⟨offset, size, length, layout.child.length, batch.rows⟩ := by
  have msg := Silmaril.Formats.Feather.V2.Temporal.Metadata.read_record w.metadata
  have body := (readBody_iff ..).mpr ⟨w.aligned, w.padded, w.bound, w.inside, rfl⟩
  have shape : layoutOf (record layout) = .ok layout := by
    simp [record, Layout.buffers, layoutOf]
  simp only [readRecord, w.source, Bool.not_true, Bool.false_eq_true, ↓reduceIte, (frame_exact w).1,
    msg, shape, Except.mapError, bind, Except.bind]
  by_cases p : parents + layout.parent.length ≤ limits.totalRows
  · by_cases c : children + layout.child.length ≤ limits.totalChildren
    · simp only [record, Nat.not_lt.mpr p, Nat.not_lt.mpr c, ↓reduceIte,
        body, p, c, true_and, ← rows_iff]
      cases h : readRows f.listSize layout (input.slice (offset + 8 + size) length) with
      | error e => simp
      | ok xs => cases batch; simp [pure, Except.pure, eq_comm, and_comm, and_assoc]
    · simp [record, p, c, Nat.not_lt.mpr p, Nat.lt_of_not_ge c]
  · simp [record, p, Nat.lt_of_not_ge p]

public theorem readback {start schemaSize : Nat} {f : Field} {rows : List Row}
    (env : EnvelopeWire limits.ipc input.toList start (.metadata schemaSize))
    (sch : SchemaBytes limits.ipc (input.slice (start + 8) schemaSize) f)
    (w : FrameAt limits input offset size length layout)
    (slots : RowsAt f.listSize layout (input.slice (offset + 8 + size) length) rows)
    {parents children : Nat} (pc : parents + rows.length ≤ limits.totalRows)
    (cc : children + rows.length * f.listSize ≤ limits.totalChildren) :
    readEnvelope limits.ipc input start = .ok (.metadata schemaSize) ∧
    readSchema limits.ipc (input.slice (start + 8) schemaSize) = .ok f ∧
    readRecord limits f input parents children offset =
      .ok ⟨offset, size, length, rows.length * f.listSize, rows⟩ := by
  have counts := spans slots
  refine ⟨(readEnvelope_iff _ _ _ _ w.source).mpr env, ?_, ?_⟩
  · rw [schema_eq sch, ite_eq_left slots.1]
  · rw [← counts.2.1] at cc ⊢
    exact (record_iff w f parents children _).mpr ⟨counts.1 ▸ pc, cc, slots, rfl⟩

end Silmaril.Proofs.Formats.Feather.V2.FixedSizeListInt32
