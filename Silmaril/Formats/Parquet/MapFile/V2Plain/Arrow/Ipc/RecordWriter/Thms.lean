module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.RecordWriter.Defs
public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.Thms
public import Silmaril.Formats.Arrow.StreamWriter.Window.Defs
import Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.RecordWriter.Bytes
import Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.RecordWriter.Metadata
import Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.RecordWriter.Emission
import Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.RecordWriter.Frame
import Silmaril.Formats.Feather.V2.MapInt32.Thms

/-! Numeric sufficiency for one physical record at any aligned subtree.
Reader counters and the caller's field declaration are separate. -/

public section

namespace Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.RecordWriter

open Feather.V2.MapInt32 (Layout Row FrameAt RowsAt record readRecord)
open Feather.V2.Temporal
open Feather.V1.FlatBuffers (FieldAbsent)
open Arrow.StreamWriter (Window)

variable {l : Arrow.Limits} {d : Layout} {len entryCap n m pos : Nat} {s : KBytes} {rs : List Row}

theorem extent (d : Layout) (len : Nat) :
    (metadata d len).wf = true ∧ (metadata d len).len = 280 :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.RecordWriter.extent d len

theorem original (ok : MetadataFits l d len)
    (wf : s.wf = true) (bytes : s.toList = (metadata d len).toList) :
    ∃ h : Metadata.BatchAt l s (record d) len, h.nodeStart = 96 ∧ h.bufferStart = 168 ∧
      FieldAbsent s h.msg.root 4 ∧ FieldAbsent s h.msg.payload 4 :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.RecordWriter.original ok wf bytes

theorem check_iff : check l entryCap n m = .ok () ↔ Fits l entryCap n m :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.RecordWriter.check_iff

theorem domain (ok : Fits l entryCap rs.length (BodyWriter.entries rs).length) :
    MetadataFits l (BodyWriter.layout rs) (length rs) :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.RecordWriter.domain ok

theorem emit_metadata (ok : MetadataFits l d len) :
    Arrow.MetadataWriter.emit l ⟨.recordBatch (record d), len⟩ = .ok (metadata d len) :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.RecordWriter.emit_metadata ok

theorem shared (ok : Fits l entryCap rs.length (BodyWriter.entries rs).length) :
    Arrow.StreamWriter.emitFrame l (message rs) (BodyWriter.body rs) = .ok (frame rs) :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.RecordWriter.shared ok

theorem emit_iff {output : KBytes} :
    emit l entryCap rs = .ok output ↔ Fits l entryCap rs.length (BodyWriter.entries rs).length ∧ output = frame rs :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.RecordWriter.emit_iff

theorem frame_extent (rs : List Row) :
    (frame rs).wf = true ∧ (frame rs).len = 288 + length rs ∧
      8 ≤ length rs ∧ length rs % 8 = 0 :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.RecordWriter.frame_extent rs

theorem placement (before after : KBytes) (rs : List Row) (hw : before.wf = true) (tw : after.wf = true) :
    let s := before ++ (frame rs ++ after)
    let stop := before.len + 288 + length rs
    s.wf = true ∧ Window (frame rs) s before.len ∧ Window after s stop ∧
      s.len = stop + after.len ∧ s.toList.take before.len = before.toList ∧ s.toList.drop stop = after.toList :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.RecordWriter.placement before after rs hw tw

theorem slices (w : Window (frame rs) s pos) :
    (s.slice (pos + 8) 280).toList = (metadata (BodyWriter.layout rs) (length rs)).toList ∧
      (s.slice (pos + 288) (length rs)).toList = (BodyWriter.body rs).toList ∧
      pos + 288 + length rs ≤ s.len :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.RecordWriter.slices w

theorem witnesses {l : Arrow.ListInt32.Stream.Limits} (ok : Fits l.ipc entryCap rs.length (BodyWriter.entries rs).length)
    (wf : s.wf = true) (aligned : pos % 8 = 0) (w : Window (frame rs) s pos) :
    Nonempty (FrameAt l s pos 280 (length rs) (BodyWriter.layout rs)) ∧
      RowsAt (BodyWriter.layout rs) (s.slice (pos + 288) (length rs)) rs :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.RecordWriter.witnesses ok wf aligned w

theorem next_cursor (name : String) (pos : Nat) (rs : List Row) :
    next (batch name pos rs) = pos + 288 + length rs := by simp [next, batch, Nat.add_assoc]

theorem progress (name : String) (rs : List Row) (aligned : pos % 8 = 0) :
    pos < next (batch name pos rs) ∧ next (batch name pos rs) % 8 = 0 := by
  rw [next_cursor]
  have := (frame_extent rs).2.2
  omega

variable {c : Caps} {name : String} {parents children : Nat}

/-- The name is supplied by the selected schema. The record supplies
only the ordered physical nodes, buffers and values. -/
theorem selected (ok : Fits c.record.ipc entryCap rs.length (BodyWriter.entries rs).length)
    (wf : s.wf = true) (aligned : pos % 8 = 0) (w : Window (frame rs) s pos) :
    Record c s name pos (batch name pos rs) := by
  obtain ⟨fr, slots⟩ := witnesses ok wf aligned w
  exact ⟨rfl, rfl, BodyWriter.layout rs, fr, slots, rfl⟩

theorem read_iff (ok : Fits c.record.ipc entryCap rs.length (BodyWriter.entries rs).length)
    (wf : s.wf = true) (aligned : pos % 8 = 0) (w : Window (frame rs) s pos) :
    readRecord c.record (field name) s parents children pos = .ok (batch name pos rs) ↔
      parents + rs.length ≤ c.record.totalRows ∧
        children + (BodyWriter.entries rs).length ≤ c.record.totalChildren := by
  obtain ⟨⟨fr⟩, slots⟩ := witnesses ok wf aligned w
  rw [Feather.V2.MapInt32.record_iff fr]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, slots, rfl⟩⟩

/-- A depleted counter rules out every successful result. -/
theorem short_counter (ok : Fits c.record.ipc entryCap rs.length (BodyWriter.entries rs).length)
    (wf : s.wf = true) (aligned : pos % 8 = 0) (w : Window (frame rs) s pos)
    (short : ¬ (parents + rs.length ≤ c.record.totalRows ∧
      children + (BodyWriter.entries rs).length ≤ c.record.totalChildren)) (b : Feather.V2.MapInt32.Batch) :
    readRecord c.record (field name) s parents children pos ≠ .ok b := by
  obtain ⟨⟨fr⟩, _⟩ := witnesses ok wf aligned w
  rw [ne_eq, Feather.V2.MapInt32.record_iff fr]
  exact fun h => short ⟨h.1, h.2.1⟩

end Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.RecordWriter
