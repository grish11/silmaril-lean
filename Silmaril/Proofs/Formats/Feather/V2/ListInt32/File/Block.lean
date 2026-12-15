module

public import Silmaril.Formats.Feather.V2.ListInt32.File.Defs
import all Silmaril.Formats.Feather.V2.ListInt32.File.Reader.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.Schema
import Silmaril.Formats.Feather.V2.ListInt32.Thms
import Silmaril.Formats.Feather.V2.Temporal.Inversion.Thms
import Silmaril.Formats.Arrow.ListInt32.Stream.Thms
import Silmaril.Formats.Arrow.Framing.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.ListInt32.File

open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.ListInt32 hiding Field
open Silmaril.Formats.Feather.V2.ListInt32
open Silmaril.Formats.Feather.V2.ListInt32.File

variable {limits : Stream.Limits} {input : KBytes} {b : FileBlock}
  {p c : Nat} {batch : Stream.Batch}

private theorem length_eq {ipc : Limits} {s : KBytes} {m : RecordBatch} {n : Nat}
    (w : Silmaril.Formats.Feather.V2.Temporal.Metadata.BatchAt
      { ipc with fields := min 2 ipc.fields } s m n) :
    bodyLength ipc s = .ok n := by
  rw [bodyLength, Temporal.Metadata.message_at w.msg (by decide)]
  rfl

private theorem row_count {layout : Stream.Layout} {body : KBytes} {xs : List Stream.Row}
    (w : Stream.RowsWire layout body xs) : xs.length = layout.parent.length :=
  w.2.2.2.2.2.2.1

private theorem complete (w : BlockAt limits.ipc input b batch)
    (cap : Budget limits (p + batch.rows.length) (c + batch.childCount)) :
    readBlock limits input p c b = .ok batch := by
  obtain ⟨off, size, len, layout, ⟨fr⟩, count, rows⟩ := w
  have frame : FrameAt limits input b.offset batch.metadataSize b.bodyLength layout :=
    ⟨fr.source, fr.envelope, fr.metadata, fr.aligned, fr.padded, fr.bound, fr.inside⟩
  rw [row_count rows, count] at cap
  have observed := (record_iff frame p c batch).mpr
    ⟨cap.1, cap.2, by rwa [Nat.add_assoc, size], by rw [← off, ← len, ← count]⟩
  simp [readBlock, (frame_exact frame).1, size, length_eq frame.metadata,
    Except.mapError, bind, Except.bind, observed]

private theorem sound (wf : input.wf = true) (h : readBlock limits input p c b = .ok batch) :
    BlockAt limits.ipc input b batch ∧ Budget limits (p + batch.rows.length) (c + batch.childCount) := by
  unfold readBlock at h
  cases env : readEnvelope limits.ipc input b.offset with
  | error e => simp [env, Except.mapError, bind, Except.bind] at h
  | ok e =>
    cases e with
    | eos => simp [env, Except.mapError, bind, Except.bind] at h
    | metadata size =>
      simp only [env, Except.mapError, bind, Except.bind] at h
      split at h <;> try contradiction
      rename_i same
      have sz := not_not.mp same
      cases read : bodyLength limits.ipc (input.slice (b.offset + 8) size) with
      | error e => simp [read] at h
      | ok n =>
        simp only [read] at h
        split at h <;> try contradiction
        rename_i equal
        obtain ⟨m, layout, body, msg, _, height, nodes, buffers, payload, rows, off, sizeRead, count, pc, cc⟩ :=
          (Stream.readRecord_wire h).data
        have shape : m = record layout := by cases m; simp_all [record]
        rw [shape] at msg
        obtain ⟨md⟩ := Silmaril.Formats.Feather.V2.Temporal.Inversion.record_iff.mp msg
        have len : batch.bodyLength = b.bodyLength :=
          (Except.ok.inj ((length_eq md).symm.trans read)).trans (not_not.mp equal)
        rw [len] at md payload
        obtain ⟨aligned, padded, bound, inside, rfl⟩ := (readBody_iff ..).mp payload
        have frame : FrameAt { ipc := limits.ipc } input b.offset size b.bodyLength layout :=
          ⟨wf, (readEnvelope_iff _ _ _ _ wf).mp env, md, aligned, padded, bound, inside⟩
        rw [Nat.add_assoc, sz] at rows
        exact ⟨⟨off, by rwa [sizeRead], len, layout, by rw [sizeRead]; exact ⟨frame⟩, count, rows⟩,
          by rw [row_count rows, height]; exact ⟨pc, cc⟩⟩

public theorem block_iff (wf : input.wf = true) :
    readBlock limits input p c b = .ok batch ↔
      BlockAt limits.ipc input b batch ∧ Budget limits (p + batch.rows.length) (c + batch.childCount) :=
  ⟨sound wf, fun ⟨w, cap⟩ => complete w cap⟩

end Silmaril.Proofs.Formats.Feather.V2.ListInt32.File
