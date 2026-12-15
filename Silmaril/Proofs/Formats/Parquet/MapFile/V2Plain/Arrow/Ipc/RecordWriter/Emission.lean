module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.RecordWriter.Defs
import Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.RecordWriter.Bytes
import Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.RecordWriter.Metadata
import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.BodyWriter.Thms
import Silmaril.Formats.Feather.V2.Temporal.Metadata.Thms
import Silmaril.Formats.Arrow.StreamWriter.Thms
import Silmaril.Formats.Arrow.MetadataWriter.Thms
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.RecordWriter

open Silmaril.Formats Parquet.MapFile.V2Plain.ToArrow.Ipc Parquet.MapFile.V2Plain.ToArrow.Ipc.RecordWriter
open Feather.V2.MapInt32 (Row Layout record)

variable {l : Arrow.Limits} {rs : List Row} {d : Layout} {entryCap n m len : Nat}

public theorem check_iff : check l entryCap n m = .ok () ↔ Fits l entryCap n m := by
  unfold check Fits
  rw [← BodyWriter.check_iff]
  cases BodyWriter.check (limits l entryCap) n m <;>
    simp [bind, Except.bind, Except.mapError]
  grind

public theorem domain (ok : Fits l entryCap rs.length (BodyWriter.entries rs).length) :
    MetadataFits l (BodyWriter.layout rs) (length rs) := by
  obtain ⟨nodes, ds⟩ := BodyWriter.widths ok.1
  refine ⟨ok.2.1, ok.2.2, ok.1.2.2.2.1, ok.1.2.2.1, ?_, ?_⟩
  · intro node mem
    obtain ⟨nulls, small⟩ := nodes node mem
    exact ⟨small, nulls.trans_lt small⟩
  · intro b mem
    have := ds b mem
    omega

private theorem serialize (ok : MetadataFits l d len) :
    Arrow.MetadataWriter.serialize l ⟨.recordBatch (record d), len⟩ = .ok (metadata d len) := by
  have nodes : (record d).nodes.any (fun a => a.length ≥ 2^63 || a.nullCount ≥ 2^63) = false := by
    apply List.any_eq_false.mpr
    intro a mem
    obtain ⟨u, v⟩ := ok.nodes a mem
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  have ds : (record d).buffers.any (fun a => a.offset ≥ 2^63 || a.length ≥ 2^63) = false := by
    apply List.any_eq_false.mpr
    intro a mem
    obtain ⟨u, v⟩ := ok.buffers a mem
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  have rows : (record d).rowCount < 2^63 := (ok.nodes d.parent (by simp [record])).1
  have cap : (record d).rowCount ≤ l.rows := ok.rows
  have fields : (record d).nodes.length ≤ l.fields := ok.fields
  have count : (record d).buffers.length ≤ 3 * l.fields := by
    change 7 ≤ _
    have := ok.fields
    omega
  have pre : Arrow.MetadataWriter.checkDomain l ⟨.recordBatch (record d), len⟩ = .ok () := by
    simp only [Arrow.MetadataWriter.checkDomain, Nat.not_le.mpr ok.body, Nat.not_le.mpr rows,
      Nat.not_lt.mpr cap, Nat.not_lt.mpr fields, Nat.not_lt.mpr count, nodes, ds, decide_false,
      Bool.or_false, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
  have size : Arrow.MetadataWriter.wireSize ⟨.recordBatch (record d), len⟩ = 280 := rfl
  simp only [Arrow.MetadataWriter.serialize, pre, size, Nat.not_lt.mpr ok.metadata,
    show ¬ 2^31 ≤ 280 by decide, ↓reduceIte]
  rfl

public theorem whole (s : KBytes) (wf : s.wf = true) :
    (s.slice 0 s.len).wf = true ∧ (s.slice 0 s.len).toList = s.toList := by
  refine ⟨KBytes.wf_slice _ _ _ wf (by omega), ?_⟩
  rw [KBytes.toList_slice _ _ _ wf (by omega), List.drop_zero, ← KBytes.length_toList _ wf, List.take_length]

public theorem emit_metadata (ok : MetadataFits l d len) :
    Arrow.MetadataWriter.emit l ⟨.recordBatch (record d), len⟩ = .ok (metadata d len) := by
  obtain ⟨wf, bytes⟩ := whole _ (extent d len).1
  obtain ⟨w, _⟩ := original ok wf bytes
  exact Arrow.MetadataWriter.emit_of_serialize_of_readback (serialize ok)
    (Feather.V2.Temporal.Metadata.read_record w)

public theorem shared (ok : Fits l entryCap rs.length (BodyWriter.entries rs).length) :
    Arrow.StreamWriter.emitFrame l (message rs) (BodyWriter.body rs) = .ok (frame rs) := by
  obtain ⟨wf, aligned, eq⟩ := BodyWriter.extent (rs := rs)
  have cap : (BodyWriter.body rs).len ≤ l.bodyBytes := eq.trans_le ok.1.2.2.2.2.2
  have checked : Arrow.StreamWriter.checkBody l (message rs) (BodyWriter.body rs) = .ok () := by
    simp [Arrow.StreamWriter.checkBody, message, length, ← eq, aligned, wf, Nat.not_lt.mpr cap]
  have written := Arrow.StreamWriter.emitFrame_of_metadata checked (emit_metadata (domain ok))
  rwa [(extent _ _).2] at written

public theorem emit_iff {output : KBytes} :
    emit l entryCap rs = .ok output ↔ Fits l entryCap rs.length (BodyWriter.entries rs).length ∧ output = frame rs := by
  unfold emit
  cases h : check l entryCap rs.length (BodyWriter.entries rs).length with
  | error e => simp [← check_iff, h, bind, Except.bind]
  | ok u =>
    cases u
    have ok := check_iff.mp h
    simp [ok, bind, Except.bind, shared ok, Except.mapError, eq_comm]

end Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.RecordWriter
