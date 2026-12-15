module

public import Silmaril.Formats.Feather.V2.LargeListViewInt32.Defs
import all Silmaril.Formats.Feather.V2.LargeListViewInt32.Reader.Defs
import all Silmaril.Proofs.Formats.Feather.V2.LargeListViewInt32.Rows
import Silmaril.Proofs.Formats.Feather.V2.LargeListViewInt32.Schema
import Silmaril.Formats.Feather.V2.Temporal.Metadata.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Formats.Arrow.Layout.Thms
import Silmaril.Formats.Feather.V2.ListViewInt32.Thms
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.LargeListViewInt32

open Silmaril.Formats.Arrow hiding Limits Field readRows Row
open Silmaril.Formats.Arrow.ListInt32.Stream (Limits)
open Silmaril.Formats.Feather.V2.ListViewInt32 (Layout View Decoded visible materialized record layoutOf FrameAt frame_exact)
open Silmaril.Formats.Feather.V2.LargeListViewInt32

variable {limits : Limits} {input : KBytes} {offset size length : Nat} {layout : Layout}

public theorem region (w : FrameAt limits input offset size length layout)
    (fit : Geometry layout (input.slice (offset + 8 + size) length))
    {b : Buffer} (member : b ∈ layout.buffers) :
    let body := input.slice (offset + 8 + size) length
    b.offset % 8 = 0 ∧ b.offset + b.length ≤ length ∧
      (Body.sliceBuffer body b).len = b.length ∧
      (Body.sliceBuffer body b).toList = (body.toList.drop b.offset).take b.length := by
  obtain ⟨_, aligned, inside⟩ := fit.1.mem_fits member
  have wf := KBytes.wf_slice _ _ _ w.source w.inside
  exact ⟨aligned, by simpa only [KBytes.len_slice] using inside,
    KBytes.len_slice .., KBytes.toList_slice _ _ _ wf inside⟩

public theorem record_iff (w : FrameAt limits input offset size length layout)
    (available : Nat) (f : Field) (parents children : Nat) (batch : Batch) :
    readRecord limits available f input parents children offset = .ok batch ↔
      parents + layout.parent.length ≤ limits.totalRows ∧
      children + layout.child.length ≤ limits.totalChildren ∧
      (visible batch.decoded.views ≤ available ∧
        RowsAt layout (input.slice (offset + 8 + size) length) batch.decoded) ∧
      batch = ⟨f, offset, size, length, layout.child.length, batch.decoded⟩ := by
  have msg := Silmaril.Formats.Feather.V2.Temporal.Metadata.read_record w.metadata
  have body := (readBody_iff ..).mpr ⟨w.aligned, w.padded, w.bound, w.inside, rfl⟩
  have shape : layoutOf (record layout) = .ok layout := by
    simp [record, Silmaril.Formats.Feather.V2.ListViewInt32.Layout.buffers, layoutOf]
  simp only [readRecord, w.source, Bool.not_true, Bool.false_eq_true, ↓reduceIte, (frame_exact w).1,
    msg, shape, Except.mapError, bind, Except.bind]
  by_cases p : parents + layout.parent.length ≤ limits.totalRows
  · by_cases c : children + layout.child.length ≤ limits.totalChildren
    · simp only [record, Nat.not_lt.mpr p, Nat.not_lt.mpr c, ↓reduceIte,
        body, p, c, true_and, ← rows_iff]
      cases h : readRows available layout (input.slice (offset + 8 + size) length) with
      | error e => simp
      | ok xs => cases batch; simp [pure, Except.pure, eq_comm, and_comm, and_left_comm, and_assoc]
    · simp [record, p, c, Nat.not_lt.mpr p, Nat.lt_of_not_ge c]
  · simp [record, p, Nat.lt_of_not_ge p]

public theorem visible_limit (w : FrameAt limits input offset size length layout)
    {vs : List View} (h : ViewsAt layout (input.slice (offset + 8 + size) length) vs)
    (available : Nat) (f : Field) (parents children : Nat)
    (pc : parents + layout.parent.length ≤ limits.totalRows)
    (cc : children + layout.child.length ≤ limits.totalChildren) (short : available < visible vs) :
    readRecord limits available f input parents children offset = .error .childLimit := by
  have msg := Silmaril.Formats.Feather.V2.Temporal.Metadata.read_record w.metadata
  have body := (readBody_iff ..).mpr ⟨w.aligned, w.padded, w.bound, w.inside, rfl⟩
  have shape : layoutOf (record layout) = .ok layout := by
    simp [record, Silmaril.Formats.Feather.V2.ListViewInt32.Layout.buffers, layoutOf]
  simp only [readRecord, w.source, Bool.not_true, Bool.false_eq_true, ↓reduceIte, (frame_exact w).1,
    msg, shape, Except.mapError, bind, Except.bind]
  simp [record, Nat.not_lt.mpr pc, Nat.not_lt.mpr cc, body, readRows, views_iff.mpr h,
    short, bind, Except.bind]
  rfl

public theorem readback {start schemaSize available : Nat} {f : Field} {out : Decoded}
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
      .ok ⟨f, offset, size, length, layout.child.length, out⟩ := by
  refine ⟨(readEnvelope_iff _ _ _ _ w.source).mpr env, schema_eq sch, ?_⟩
  apply (record_iff w available f parents children _).mpr
  exact ⟨(spans slots).1 ▸ pc, cc, ⟨(charge slots) ▸ mc, slots⟩, rfl⟩

end Silmaril.Proofs.Formats.Feather.V2.LargeListViewInt32
