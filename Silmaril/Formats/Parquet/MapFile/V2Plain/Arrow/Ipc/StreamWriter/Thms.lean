module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.StreamWriter.Defs
public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.Thms
public import Silmaril.Formats.Arrow.StreamWriter.Window.Defs
import Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.StreamWriter.Emission
import Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.StreamWriter.Chain
import Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.StreamWriter.Stream
import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.RecordWriter.Thms

/-! Whole-stream numeric admission, exact physical readback and
separate typed observations on the unique-key domain. -/

public section

namespace Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.StreamWriter

open Arrow.StreamWriter (Window)

variable {l : Caps} {entryCap : Nat} {name : String} {ps qs : Groups} {out : KBytes}

theorem check_iff : check l name ps = .ok () ↔ Totals l name ps :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.StreamWriter.check_iff

theorem emit_iff : emit l entryCap name ps = .ok out ↔ Fits l entryCap name ps ∧ out = bytes name ps :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.StreamWriter.emit_iff

theorem record_error {post : Groups} {rs : List Feather.V2.MapInt32.Row} {e : RecordWriter.Refusal}
    (totals : Totals l name (ps ++ rs :: post)) (early : PerRecord l entryCap ps)
    (bad : RecordWriter.check l.record.ipc entryCap rs.length (BodyWriter.entries rs).length = .error e) :
    emit l entryCap name (ps ++ rs :: post) = .error (.record ps.length e) :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.StreamWriter.record_error totals early bad

theorem extent (name : String) (ps : Groups) : (bytes name ps).len = byteSize name ps :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.StreamWriter.extent name ps

theorem observations (name : String) (ps : Groups) :
    let bs := batches name ps
    groups bs = ps ∧ bs.length = ps.length ∧ height bs = rowCount ps ∧ count bs = entryCount ps :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.StreamWriter.observations name ps

theorem positions (name : String) (ps qs : Groups) :
    batches name (ps ++ qs) = batches name ps ++ placed name (cursor name ps) qs :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.StreamWriter.positions name ps qs

theorem cut (ok : Fits l entryCap name (ps ++ qs)) :
    Prefix l (bytes name (ps ++ qs)) name (SchemaWriter.size name.utf8ByteSize)
      (cursor name ps) (batches name ps) ∧
    Window (tail qs) (bytes name (ps ++ qs)) (cursor name ps) ∧ (cursor name ps) % 8 = 0 :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.StreamWriter.cut ok

theorem wire (ok : Fits l entryCap name ps) :
    Wire l (bytes name ps) name (SchemaWriter.size name.utf8ByteSize) (cursor name ps) (batches name ps) :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.StreamWriter.wire ok

theorem resume (ok : Fits l entryCap name (ps ++ qs)) :
    records l (bytes name (ps ++ qs)) name ps.length (cursor name ps) (rowCount ps) (entryCount ps)
      (l.record.ipc.batches - ps.length) = .ok (placed name (cursor name ps) qs) :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.StreamWriter.resume ok

theorem typed (ok : Fits l entryCap name ps) (distinct : ToArrow.Admitted ps) :
    ToArrow.Ipc.read l (bytes name ps) = .ok ⟨name, ps, distinct⟩ ∧
      ToArrow.Exact (Logical.events ⟨name, ps, distinct⟩) name ps distinct :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.StreamWriter.typed ok distinct

theorem cursor_next (name : String) (ps : Groups) (rs : List Feather.V2.MapInt32.Row) :
    cursor name (ps ++ [rs]) = next (RecordWriter.batch name (cursor name ps) rs) ∧
    cursor name ps < cursor name (ps ++ [rs]) := by
  simp [cursor, recordBytes, RecordWriter.next_cursor, Nat.add_assoc]
  omega

/-- Inserting a framed zero-row batch strictly changes the wire length. -/
theorem empty_record (name : String) (ps qs : Groups) :
    (bytes name (ps ++ [] :: qs)).len = (bytes name (ps ++ qs)).len + 296 := by
  simp [extent, byteSize, cursor, recordBytes, show RecordWriter.length [] = 8 from rfl]
  omega

theorem budgets (ok : Fits l entryCap name ps) :
    (bytes name ps).len ≤ l.maxBytes ∧ ps.length ≤ l.record.ipc.batches ∧
      rowCount ps ≤ l.record.totalRows ∧ entryCount ps ≤ l.record.totalChildren :=
  ⟨(wire ok).header.cap, ok.1.1, ok.1.2.1, ok.1.2.2.1⟩

theorem readback (ok : Fits l entryCap name ps) :
    emit l entryCap name ps = .ok (bytes name ps) ∧
      physical l (bytes name ps) = .ok (name, batches name ps) ∧ groups (batches name ps) = ps :=
  ⟨emit_iff.mpr ⟨ok, rfl⟩, Ipc.physical_eq (wire ok), (observations name ps).1⟩

theorem duplicate (ok : Fits l entryCap name ps) (bad : ¬ ToArrow.Admitted ps) :
    physical l (bytes name ps) = .ok (name, batches name ps) ∧ Ipc.read l (bytes name ps) = .error .duplicate :=
  ⟨(readback ok).2.1, Ipc.duplicate (wire ok) ((observations name ps).1.symm ▸ bad)⟩

theorem cuts (name : String) (distinct : ToArrow.Admitted ps) :
    (ToArrow.batches name ps distinct).map (·.rowCount) = ps.map List.length := by
  have h := congrArg (List.map Arrow.RecursiveSchema.Batch.Rows.Observation.rowCount)
    (ToArrow.erase_groups name ps distinct)
  simpa [List.map_map, Function.comp_def, Arrow.RecursiveSchema.Stream.Events.eraseBatchWith, ToArrow.observation] using h

end Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.StreamWriter
