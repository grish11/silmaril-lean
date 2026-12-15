module

public import Silmaril.Formats.Feather.V2.ListViewInt32.File.Defs
import all Silmaril.Formats.Feather.V2.ListInt32.File.Reader.Defs
import all Silmaril.Formats.Feather.V2.ListViewInt32.Reader.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.Schema
import Silmaril.Formats.Feather.V2.ListViewInt32.Thms
import Silmaril.Formats.Feather.V2.Temporal.Metadata.Thms
import Silmaril.Formats.Feather.V2.Temporal.Inversion.Thms
import Silmaril.Formats.Arrow.Framing.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.ListViewInt32.File

open Silmaril.Formats.Arrow hiding Field readRows
open Silmaril.Formats.Feather.V2.ListViewInt32
open Silmaril.Formats.Feather.V2.ListViewInt32.File
open Silmaril.Formats.Feather.V2.ListInt32.File (Budget bodyLength)

variable {limits : Silmaril.Formats.Arrow.ListInt32.Stream.Limits} {input : KBytes}
  {f : Field} {b : FileBlock} {p c available : Nat} {batch : Batch}

/-- The Message header extent does not inspect the node-vector limit. -/
private theorem length_eq {ipc : Limits} {s : KBytes} {m : RecordBatch} {n : Nat}
    (w : Silmaril.Formats.Feather.V2.Temporal.Metadata.BatchAt
      { ipc with fields := min 2 ipc.fields } s m n) :
    bodyLength ipc s = .ok n := by
  unfold bodyLength
  rw [Temporal.Metadata.message_at w.msg (by decide)]
  rfl

public theorem block_eq {size : Nat} {l : Layout}
    (fr : FrameAt limits input b.offset size b.bodyLength l) (sz : 8 + size = b.metadataLength) :
    readBlock limits available f input p c b = readRecord limits available f input p c b.offset := by
  simp [readBlock, (frame_exact fr).1, sz, length_eq fr.metadata,
    Except.mapError, bind, Except.bind]

private theorem complete (w : BlockAt limits.ipc f input b batch)
    (cap : Within limits available (p + batch.decoded.rows.length) (c + batch.childCount) (visible batch.decoded.views)) :
    readBlock limits available f input p c b = .ok batch := by
  obtain ⟨field, off, size, len, layout, ⟨fr⟩, count, rows⟩ := w
  have frame : FrameAt limits input b.offset batch.metadataSize b.bodyLength layout :=
    ⟨fr.source, fr.envelope, fr.metadata, fr.aligned, fr.padded, fr.bound, fr.inside⟩
  rw [(spans rows).1, count] at cap
  rw [block_eq frame size, record_iff frame]
  exact ⟨cap.1.1, cap.1.2, ⟨cap.2, by rwa [Nat.add_assoc, size]⟩,
    by rw [← field, ← off, ← len, ← count]⟩

public theorem payload {size : Nat} {l : Layout}
    (w : BlockAt limits.ipc f input b batch)
    (fr : FrameAt limits input b.offset size b.bodyLength l) (sz : 8 + size = b.metadataLength) :
    batch.decoded.rows.length = l.parent.length ∧ batch.childCount = l.child.length ∧
      RowsAt l (input.slice (b.offset + b.metadataLength) b.bodyLength) batch.decoded := by
  obtain ⟨_, _, length, _, other, ⟨frame⟩, count, rows⟩ := w
  have eq : batch.metadataSize = size := Nat.add_left_cancel (length.trans sz.symm)
  rw [eq] at frame
  have same := Except.ok.inj ((Silmaril.Formats.Feather.V2.Temporal.Metadata.read_record frame.metadata).symm.trans
    (Silmaril.Formats.Feather.V2.Temporal.Metadata.read_record fr.metadata))
  have records : record other = record l := by simpa using same
  have inverse (ly : Layout) : layoutOf (record ly) = .ok ly := by simp [record, Layout.buffers, layoutOf]
  have both := congrArg layoutOf records
  rw [inverse, inverse] at both
  have layouts := Except.ok.inj both
  subst other
  exact ⟨(spans rows).1, count, rows⟩

public theorem cost {ipc : Limits} (w : BlockAt ipc f input b batch) :
    batch.childCount = batch.decoded.children.length ∧
      visible batch.decoded.views = materialized batch.decoded.rows := by
  obtain ⟨_, _, _, _, _, _, count, rows⟩ := w
  exact ⟨count.trans (spans rows).2.2.1.symm, (charge rows).symm⟩

/-- Parent and physical limits are checked before decoding the body. -/
public theorem count_error {size : Nat} {l : Layout}
    (fr : FrameAt limits input b.offset size b.bodyLength l) (sz : 8 + size = b.metadataLength)
    (short : ¬ Budget limits (p + l.parent.length) (c + l.child.length)) :
    readBlock limits available f input p c b =
      .error (if limits.totalRows < p + l.parent.length then .rowLimit else .childLimit) := by
  rw [block_eq fr sz]
  have msg := Silmaril.Formats.Feather.V2.Temporal.Metadata.read_record fr.metadata
  have shape : layoutOf (record l) = .ok l := by simp [record, Layout.buffers, layoutOf]
  simp only [readRecord, fr.source, Bool.not_true, Bool.false_eq_true, ↓reduceIte, (frame_exact fr).1,
    msg, shape, Except.mapError, bind, Except.bind]
  by_cases pc : limits.totalRows < p + l.parent.length
  · simp [record, pc]
    rfl
  · have cc : limits.totalChildren < c + l.child.length := by unfold Budget at short; omega
    simp [record, pc, cc]
    rfl

private theorem layout_eq {m : RecordBatch} {l : Layout} (h : layoutOf m = .ok l) :
    m = record l := by
  unfold layoutOf at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  obtain rfl := Except.ok.inj h
  cases m
  simp_all [record, Layout.buffers]

/-- Recover only the frame here. The existing record law handles the
payload, masks and all three budgets. -/
private theorem recover {size : Nat} (wf : input.wf = true)
    (env : readEnvelope limits.ipc input b.offset = .ok (.metadata size))
    (len : bodyLength limits.ipc (input.slice (b.offset + 8) size) = .ok b.bodyLength)
    (h : readRecord limits available f input p c b.offset = .ok batch) :
    ∃ l, Nonempty (FrameAt limits input b.offset size b.bodyLength l) := by
  simp only [readRecord, wf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, env,
    Except.mapError, bind, Except.bind] at h
  cases msg : readMessage { limits.ipc with fields := min 2 limits.ipc.fields }
      (input.slice (b.offset + 8) size) with
  | error e => simp [msg] at h
  | ok message =>
    simp only [msg] at h
    split at h <;> try contradiction
    rename_i m kind
    cases shape : layoutOf m with
    | error e => simp [shape] at h
    | ok l =>
      simp only [shape] at h
      split at h <;> try contradiction
      split at h <;> try contradiction
      cases payload : readBody limits.ipc input (b.offset + 8 + size) message.bodyLength with
      | error e => simp [payload] at h
      | ok body =>
        have header : message = ⟨.recordBatch m, message.bodyLength⟩ := by cases message; simp_all
        rw [header, layout_eq shape] at msg
        obtain ⟨md⟩ := Silmaril.Formats.Feather.V2.Temporal.Inversion.record_iff.mp msg
        have eq := Except.ok.inj ((length_eq md).symm.trans len)
        rw [eq] at md payload
        obtain ⟨aligned, padded, bound, inside, _⟩ := (readBody_iff ..).mp payload
        exact ⟨l, ⟨wf, (readEnvelope_iff _ _ _ _ wf).mp env, md, aligned, padded, bound, inside⟩⟩

private theorem sound (wf : input.wf = true) (h : readBlock limits available f input p c b = .ok batch) :
    BlockAt limits.ipc f input b batch ∧
      Within limits available (p + batch.decoded.rows.length) (c + batch.childCount) (visible batch.decoded.views) := by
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
      cases len : bodyLength limits.ipc (input.slice (b.offset + 8) size) with
      | error e => simp [len] at h
      | ok n =>
        simp only [len] at h
        split at h <;> try contradiction
        rename_i equal
        rw [not_not.mp equal] at len
        obtain ⟨l, ⟨fr⟩⟩ := recover wf env len h
        obtain ⟨pc, cc, ⟨allow, rows⟩, eq⟩ := (record_iff fr available f p c batch).mp h
        rw [Nat.add_assoc, sz] at rows
        rw [eq]
        exact ⟨⟨rfl, rfl, sz, rfl, l, ⟨fr.source, fr.envelope, fr.metadata, fr.aligned, fr.padded,
          fr.bound, fr.inside⟩, rfl, rows⟩, ⟨by simpa only [(spans rows).1] using pc, cc⟩, allow⟩

public theorem block_iff (wf : input.wf = true) :
    readBlock limits available f input p c b = .ok batch ↔
      BlockAt limits.ipc f input b batch ∧
      Within limits available (p + batch.decoded.rows.length) (c + batch.childCount) (visible batch.decoded.views) :=
  ⟨sound wf, fun ⟨w, cap⟩ => complete w cap⟩

end Silmaril.Proofs.Formats.Feather.V2.ListViewInt32.File
