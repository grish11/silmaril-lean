module

public import Silmaril.Formats.Feather.V2.FixedSizeListInt32.File.Defs
import all Silmaril.Proofs.Formats.Feather.V2.ListInt32.File.Block
import Silmaril.Formats.Feather.V2.FixedSizeListInt32.Thms
import Silmaril.Formats.Feather.V2.Temporal.Inversion.Thms
import Silmaril.Formats.Arrow.Framing.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.FixedSizeListInt32.File

open Silmaril.Formats.Arrow hiding Field readRows
open Silmaril.Formats.Arrow.ListInt32.Stream (Batch)
open Silmaril.Formats.Feather.V2.FixedSizeListInt32
open Silmaril.Formats.Feather.V2.FixedSizeListInt32.File
open Silmaril.Formats.Feather.V2.ListInt32.File (Budget bodyLength)

variable {limits : Silmaril.Formats.Arrow.ListInt32.Stream.Limits} {input : KBytes}
  {f : Field} {b : FileBlock} {p c : Nat} {batch : Batch}

public theorem block_eq {size : Nat} {l : Layout}
    (fr : FrameAt limits input b.offset size b.bodyLength l) (sz : 8 + size = b.metadataLength) :
    readBlock limits f input p c b = readRecord limits f input p c b.offset := by
  simp [readBlock, (frame_exact fr).1, sz, ListInt32.File.length_eq fr.metadata,
    Except.mapError, bind, Except.bind]

public theorem count_eq {ipc : Limits} {width : Nat} (w : BlockAt ipc width input b batch) :
    batch.childCount = batch.rows.length * width := by
  obtain ⟨_, _, _, _, _, count, rows⟩ := w
  exact count.trans (spans rows).2.1

private theorem complete (w : BlockAt limits.ipc f.listSize input b batch)
    (cap : Budget limits (p + batch.rows.length) (c + batch.childCount)) :
    readBlock limits f input p c b = .ok batch := by
  obtain ⟨off, size, len, layout, ⟨fr⟩, count, rows⟩ := w
  have frame : FrameAt limits input b.offset batch.metadataSize b.bodyLength layout :=
    ⟨fr.source, fr.envelope, fr.metadata, fr.aligned, fr.padded, fr.bound, fr.inside⟩
  rw [(spans rows).1, count] at cap
  rw [block_eq frame size, record_iff frame]
  exact ⟨cap.1, cap.2, by rwa [Nat.add_assoc, size], by rw [← off, ← len, ← count]⟩

private theorem layout_eq {m : RecordBatch} {l : Layout} (h : layoutOf m = .ok l) :
    m = record l := by
  unfold layoutOf at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  obtain rfl := Except.ok.inj h
  cases m
  simp_all [record, Layout.buffers]

/-- Recover only the frame here. The existing record law handles the
payload, masks and both running budgets. -/
private theorem recover {size : Nat} (wf : input.wf = true)
    (env : readEnvelope limits.ipc input b.offset = .ok (.metadata size))
    (len : bodyLength limits.ipc (input.slice (b.offset + 8) size) = .ok b.bodyLength)
    (h : readRecord limits f input p c b.offset = .ok batch) :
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
        have eq := Except.ok.inj ((ListInt32.File.length_eq md).symm.trans len)
        rw [eq] at md payload
        obtain ⟨aligned, padded, bound, inside, _⟩ := (readBody_iff ..).mp payload
        exact ⟨l, ⟨wf, (readEnvelope_iff _ _ _ _ wf).mp env, md, aligned, padded, bound, inside⟩⟩

private theorem sound (wf : input.wf = true) (h : readBlock limits f input p c b = .ok batch) :
    BlockAt limits.ipc f.listSize input b batch ∧ Budget limits (p + batch.rows.length) (c + batch.childCount) := by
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
        obtain ⟨pc, cc, rows, eq⟩ := (record_iff fr f p c batch).mp h
        rw [Nat.add_assoc, sz] at rows
        rw [eq]
        exact ⟨⟨rfl, sz, rfl, l, ⟨fr.source, fr.envelope, fr.metadata, fr.aligned, fr.padded,
          fr.bound, fr.inside⟩, rfl, rows⟩, by simpa only [(spans rows).1] using pc, cc⟩

public theorem block_iff (wf : input.wf = true) :
    readBlock limits f input p c b = .ok batch ↔
      BlockAt limits.ipc f.listSize input b batch ∧ Budget limits (p + batch.rows.length) (c + batch.childCount) :=
  ⟨sound wf, fun ⟨w, cap⟩ => complete w cap⟩

end Silmaril.Proofs.Formats.Feather.V2.FixedSizeListInt32.File
