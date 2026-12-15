module

public import Silmaril.Formats.Arrow.MetadataWriter.Float32Schema.Defs
import Silmaril.Proofs.Formats.Arrow.MetadataWriter.Float32Schema.Schema
import Silmaril.Proofs.Formats.Arrow.MetadataWriter.Float32Schema.Record
import Silmaril.Formats.Arrow.StreamWriter.Thms
import Silmaril.Formats.Arrow.StreamWriter.Window.Thms
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Formats.Arrow.MetadataWriter.Float32Schema

open Silmaril.Formats.Arrow Silmaril.Formats.Arrow.MetadataWriter.Float32Schema
open StreamWriter (Window eos)

variable {rows : Nat} {cs : List Words} {l : ObservationLimits}

public theorem one_record (sch : SchemaBounds l.ipc (cs.map Words.field))
    (shape : Shape rows cs) (caps : RecordBounds l cs.length rows) (fuel : 0 < l.ipc.batches) :
    let fs := cs.map Words.field
    let wire := header fs ++ (frame rows cs ++ StreamWriter.eos)
    emitSchema l.ipc fs = .ok (header fs) ∧
    ∃ b : Binding l.ipc wire, bindSchema l.ipc wire = .ok b ∧ b.fields = fs ∧
      emitRecord l b rows cs = .ok (frame rows cs) ∧
      ∃ f, Stream.readBatches l.ipc wire (b.fields.map carrier) l.ipc.batches b.next [] = .ok [f] ∧
        f.metadata.rowCount = rows ∧ decode l b f = .ok (observe rows cs) := by
  let fs := cs.map Words.field
  let wire := header fs ++ (frame rows cs ++ eos)
  have wf : wire.wf = true := KBytes.wf_append (header_wf fs) (KBytes.wf_append (frame_wf shape caps) rfl)
  obtain ⟨b, bound, fields, cursor⟩ := bind_schema sch wf (.left .self _)
  have size := metadata_extent fs
  have len : (header fs).len = 8 + schemaSize fs := by change 8 + (metadata fs).len = _; rw [size.2.1]
  have start : b.next = (header fs).len := cursor.trans len.symm
  have w : Window (frame rows cs) wire b.next := by
    rw [start]
    exact .right _ (.left .self _)
  have aligned : b.next % 8 = 0 := by rw [start, len]; omega
  obtain ⟨pad, _, f, count, decoded, step⟩ := read_record_at b fields.symm shape caps w aligned
  refine ⟨emit_schema sch, b, bound, fields, (emit_record b fields.symm shape caps).1, f, ?_, count, decoded⟩
  have last : Window eos wire (b.next + (frame rows cs).len) := by
    rw [start]
    exact .right _ (.right _ .self)
  have stop := last.readEnvelope_at pad (by rfl) (StreamWriter.read_eos l.ipc)
  have endAt : b.next + (frame rows cs).len + 8 = wire.len := by
    rw [start]
    exact Nat.add_assoc ..
  change Stream.readBatches l.ipc wire _ _ _ _ = _
  rw [show l.ipc.batches = (l.ipc.batches - 1) + 1 by omega, step, Stream.readBatches, stop]
  simp [endAt, bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Formats.Arrow.MetadataWriter.Float32Schema
