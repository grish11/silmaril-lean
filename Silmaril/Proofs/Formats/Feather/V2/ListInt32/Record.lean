module

public import Silmaril.Formats.Feather.V2.ListInt32.Defs
import Silmaril.Proofs.Formats.Feather.V2.ListInt32.Rows
import Silmaril.Formats.Feather.V2.Temporal.Metadata.Thms
import Silmaril.Formats.Arrow.Framing.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.ListInt32

open Silmaril.Formats.Arrow hiding Limits Row readRows
open Silmaril.Formats.Arrow.ListInt32.Stream
open Silmaril.Formats.Feather.V2.ListInt32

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
    (parents children : Nat) (batch : Batch) :
    readRecord limits input parents children offset size = .ok batch ↔
      parents + layout.parent.length ≤ limits.totalRows ∧
      children + layout.child.length ≤ limits.totalChildren ∧
      RowsWire layout (input.slice (offset + 8 + size) length) batch.rows ∧
      batch = ⟨offset, size, length, layout.child.length, batch.rows⟩ := by
  have msg := Silmaril.Formats.Feather.V2.Temporal.Metadata.read_record w.metadata
  have body := (readBody_iff ..).mpr ⟨w.aligned, w.padded, w.bound, w.inside, rfl⟩
  have shape : layoutOf (record layout) = .ok layout := by
    simp [record, Layout.buffers, layoutOf]
  simp only [readRecord, msg, shape, Except.mapError, bind, Except.bind]
  by_cases p : parents + layout.parent.length ≤ limits.totalRows
  · by_cases c : children + layout.child.length ≤ limits.totalChildren
    · simp only [record, Nat.not_lt.mpr p, Nat.not_lt.mpr c, ↓reduceIte,
        body, p, c, true_and, ← rows_iff]
      cases h : readRows layout (input.slice (offset + 8 + size) length) with
      | error e => simp
      | ok xs => cases batch; simp [pure, Except.pure, eq_comm, and_comm, and_assoc]
    · simp [record, p, c, Nat.not_lt.mpr p, Nat.lt_of_not_ge c]
  · simp [record, p, Nat.lt_of_not_ge p]

end Silmaril.Proofs.Formats.Feather.V2.ListInt32
