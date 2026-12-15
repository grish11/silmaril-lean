module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.StreamWriter.Defs
import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.RecordWriter.Thms
import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.SchemaWriter.Thms
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.StreamWriter

open Silmaril.Formats
open Parquet.MapFile.V2Plain.ToArrow (Groups)
open Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc
open Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.StreamWriter

variable {l : Caps} {name : String} {ps : Groups} {entryCap j : Nat} {out : KBytes}

public theorem tail_extent (ps : Groups) :
    (tail ps).wf = true ∧ (tail ps).len = recordBytes ps + 8 := by
  induction ps with
  | nil => exact ⟨rfl, rfl⟩
  | cons rs ps ih =>
    obtain ⟨wf, len, _⟩ := RecordWriter.frame_extent rs
    refine ⟨KBytes.wf_append wf ih.1, ?_⟩
    change (RecordWriter.frame rs).len + (tail ps).len = _
    simp [len, ih.2, recordBytes, Nat.add_assoc]

public theorem extent (name : String) (ps : Groups) : (bytes name ps).len = byteSize name ps := by
  rw [bytes, (SchemaWriter.suffix name (tail ps)).2.1, (tail_extent ps).2, byteSize, cursor, Nat.add_assoc]

public theorem check_iff : check l name ps = .ok () ↔ Totals l name ps := by
  unfold check Totals
  rw [← SchemaWriter.check_iff]
  cases SchemaWriter.check l name.utf8ByteSize (recordBytes ps + 8) <;> simp [Except.mapError] <;> grind

private theorem write_ok (ok : PerRecord l entryCap ps) : write l entryCap j ps = .ok (tail ps) := by
  induction ps generalizing j with
  | nil => rfl
  | cons rs ps ih =>
    have first := RecordWriter.emit_iff.mpr ⟨ok rs (by simp), rfl⟩
    have rest := ih (j := j + 1) (fun a mem => ok a (by simp [mem]))
    simp [write, first, rest, tail, Except.mapError, bind, Except.bind, pure, Except.pure]

private theorem written (h : write l entryCap j ps = .ok out) : PerRecord l entryCap ps := by
  induction ps generalizing j out with
  | nil => simp [PerRecord]
  | cons rs ps ih =>
    cases f : RecordWriter.emit l.record.ipc entryCap rs with
    | error e => simp [write, f, Except.mapError, bind, Except.bind] at h
    | ok a =>
      cases r : write l entryCap (j + 1) ps with
      | error e => simp [write, f, r, Except.mapError, bind, Except.bind] at h
      | ok b =>
        intro x mem
        rcases List.mem_cons.mp mem with rfl | more
        · exact (RecordWriter.emit_iff.mp f).1
        · exact ih r x more

public theorem emit_ok (ok : Fits l entryCap name ps) : emit l entryCap name ps = .ok (bytes name ps) := by
  obtain ⟨wf, len⟩ := tail_extent ps
  have hdr := SchemaWriter.prepend_iff.mpr ⟨len.symm ▸ ok.1.2.2.2, wf, rfl⟩
  simp [emit, check_iff.mpr ok.1, write_ok ok.2, hdr, bytes, Except.mapError, bind, Except.bind]

public theorem emit_iff : emit l entryCap name ps = .ok out ↔ Fits l entryCap name ps ∧ out = bytes name ps := by
  constructor
  · intro h
    cases c : check l name ps with
    | error e => simp [emit, c, bind, Except.bind] at h
    | ok u =>
      cases u
      cases w : write l entryCap 0 ps with
      | error e => simp [emit, c, w, bind, Except.bind] at h
      | ok a =>
        have ok : Fits l entryCap name ps := ⟨check_iff.mp c, written w⟩
        exact ⟨ok, Except.ok.inj (h.symm.trans (emit_ok ok))⟩
  · rintro ⟨ok, rfl⟩
    exact emit_ok ok

private theorem write_error {post : Groups} {rs : List Feather.V2.MapInt32.Row} {e : RecordWriter.Refusal}
    (early : PerRecord l entryCap ps)
    (bad : RecordWriter.check l.record.ipc entryCap rs.length (BodyWriter.entries rs).length = .error e) :
    write l entryCap j (ps ++ rs :: post) = .error (.record (j + ps.length) e) := by
  induction ps generalizing j with
  | nil => simp [write, RecordWriter.emit, bad, Except.mapError, bind, Except.bind]
  | cons a ps ih =>
    have first := RecordWriter.emit_iff.mpr ⟨early a (by simp), rfl⟩
    have rest := ih (j := j + 1) (fun x mem => early x (by simp [mem]))
    simp [write, first, rest, Except.mapError, bind, Except.bind]
    omega

public theorem record_error {post : Groups} {rs : List Feather.V2.MapInt32.Row} {e : RecordWriter.Refusal}
    (totals : Totals l name (ps ++ rs :: post)) (early : PerRecord l entryCap ps)
    (bad : RecordWriter.check l.record.ipc entryCap rs.length (BodyWriter.entries rs).length = .error e) :
    emit l entryCap name (ps ++ rs :: post) = .error (.record ps.length e) := by
  simp [emit, check_iff.mpr totals, write_error early bad, bind, Except.bind]

end Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.StreamWriter
