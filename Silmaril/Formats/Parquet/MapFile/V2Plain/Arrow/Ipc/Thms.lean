module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.Wire
public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Thms
import Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.Stream

/-! Original IPC Map stream sufficiency and agreement of two independent
inputs. The agreement theorem makes no assertion about IPC emission. -/

public section

namespace Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc

open Feather.V2
variable {l : Caps} {s : KBytes} {name : String} {size pos stop : Nat} {bs : List MapInt32.Batch}

theorem header (h : Header l s name size) :
    start l s = .ok (name, 8 + size) ∧ (s.slice 8 size).toList = (s.toList.drop 8).take size :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.header h

theorem labels (w : MapInt32.FieldAt s pos (field name)) (named : name ≠ "") :
    w.parent.label = some name ∧ w.entries.label = some "entries" ∧
      w.key.name = some "key" ∧ w.value.name = some "value" :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.labels w named

theorem short_input (wf : s.wf = true) (short : l.maxBytes < s.len) :
    read l s = .error .byteLimit :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.short_input wf short

theorem cuts (ok : ToArrow.Admitted (groups bs)) :
    (ToArrow.batches name (groups bs) ok).map (·.rowCount) = bs.map (·.rows.length) :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.cuts ok

theorem profile_refusal (wf : s.wf = true) (bound : s.len ≤ l.maxBytes)
    (env : Arrow.EnvelopeWire l.record.ipc s.toList 0 (.metadata size)) {f : MapInt32.Field}
    (schemaBytes : MapInt32.SchemaBytes l.record.ipc (s.slice 8 size) f)
    (bad : f.name = "" ∨ f ≠ field f.name) : read l s = .error .profile :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.profile_refusal wf bound env schemaBytes bad

theorem one {b : MapInt32.Batch} (w : Record l s name pos b) (j parents children : Nat)
    (rows : parents + b.rows.length ≤ l.record.totalRows) (entries : children + b.entryCount ≤ l.record.totalChildren) :
    terminal l s j pos = .ok false ∧ MapInt32.readRecord l.record (field name) s parents children pos = .ok b :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.one w j parents children rows entries

theorem record_at (w : Chain l s name pos stop bs) (j : Nat) (hj : j < bs.length) :
    Record l s name ((bs.take j).foldl (fun _ b => next b) pos) bs[j] :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.record_at w j hj

theorem record_bounds {b : MapInt32.Batch} (w : Record l s name pos b) :
    b.metadataSize ≤ l.record.ipc.metadataBytes ∧ b.bodyLength ≤ l.record.ipc.bodyBytes ∧
      b.rows.length ≤ l.record.ipc.rows ∧ 4 ≤ l.record.ipc.fields ∧ pos < next b ∧ next b ≤ s.len :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.record_bounds w

theorem extent (w : Chain l s name pos stop bs) :
    stop = pos + (bs.map (fun b => 8 + b.metadataSize + b.bodyLength)).sum :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.extent w

theorem budgets (w : Wire l s name size stop bs) :
    bs.length ≤ l.record.ipc.batches ∧ height bs ≤ l.record.totalRows ∧ count bs ≤ l.record.totalChildren :=
  ⟨w.batches, w.parents, w.children⟩

theorem serialized (w : Wire l s name size stop bs) :
    8 + size + (bs.map (fun b => 8 + b.metadataSize + b.bodyLength)).sum + 8 = s.len ∧ s.len ≤ l.maxBytes :=
  ⟨by rw [← extent w.chain, w.exactEnd], w.header.cap⟩

/-- At the next original cursor, only completed physical records have been charged. -/
theorem continuation (w : Prefix l s name size stop bs) :
    physical l s = (records l s name bs.length stop (height bs) (count bs)
      (l.record.ipc.batches - bs.length)).map (fun more => (name, bs ++ more)) :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.continuation w

theorem physical_eq (w : Wire l s name size stop bs) : physical l s = .ok (name, bs) :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.physical_eq w

theorem read_eq (w : Wire l s name size stop bs) :
    read l s = if ok : ToArrow.Admitted (groups bs) then .ok ⟨name, groups bs, ok⟩ else .error .duplicate :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.read_eq w

theorem admitted (w : Wire l s name size stop bs) (ok : ToArrow.Admitted (groups bs)) :
    read l s = .ok ⟨name, groups bs, ok⟩ ∧
      ToArrow.Exact (Logical.events ⟨name, groups bs, ok⟩) name (groups bs) ok :=
  ⟨by rw [read_eq w, dite_eq_left ok], rfl, rfl⟩

theorem duplicate (w : Wire l s name size stop bs) (bad : ¬ ToArrow.Admitted (groups bs)) :
    read l s = .error .duplicate := by rw [read_eq w, dite_eq_right bad]

/-- Same complete typed trace, given independent IPC and Parquet evidence for the same cuts. -/
theorem agreement (w : Wire l s name size stop bs) {caps : Limits} {r : Root}
    (f : File caps r) (bound : f.toOrigin.admitted) (sameName : name = f.names.outer)
    (sameCuts : groups bs = f.parts) (ok : ToArrow.Admitted f.parts) :
    (read l s).map Logical.events = .ok (ToArrow.read r caps f.bytes) :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.agreement w f bound sameName sameCuts ok

theorem truncated (w : Prefix l s name size stop bs) (aligned : stop % 8 = 0)
    (short : s.len < stop + 8) : read l s = .error (.record bs.length stop (.envelope (.malformed .truncated))) :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.truncated w aligned short

theorem trailing (w : Prefix l s name size stop bs)
    (eos : Arrow.EnvelopeWire l.record.ipc s.toList stop .eos) (extra : stop + 8 < s.len) :
    read l s = .error (.record bs.length stop .trailingBytes) :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.trailing w eos extra

theorem exhausted (w : Prefix l s name size stop bs) (limit : l.record.ipc.batches = bs.length)
    {n : Nat} (env : Arrow.EnvelopeWire l.record.ipc s.toList stop (.metadata n)) :
    read l s = .error (.record bs.length stop .batchLimit) :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.exhausted w limit env

/-- Failure of the next record takes precedence even if earlier rows contain duplicate keys. -/
theorem bad_record (w : Prefix l s name size stop bs) (room : bs.length < l.record.ipc.batches)
    {n len : Nat} {layout : MapInt32.Layout} (frame : MapInt32.FrameAt l.record s stop n len layout)
    (bad : l.record.totalRows < height bs + layout.parent.length ∨
      l.record.totalChildren < count bs + layout.entries.length ∨
      ¬ ∃ rows, MapInt32.RowsAt layout (s.slice (stop + 8 + n) len) rows) :
    ∃ cause, read l s = .error (.record bs.length stop cause) :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.bad_record w room frame bad

end Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc
