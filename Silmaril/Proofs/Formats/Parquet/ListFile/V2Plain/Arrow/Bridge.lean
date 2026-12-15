module

public import Silmaril.Formats.Parquet.ListFile.V2Plain.Arrow.Defs
public import Silmaril.Formats.Parquet.ListFile.V2Plain.Wire
import Silmaril.Formats.Parquet.ListFile.V2Plain.Thms
import Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.Arrow.Projection
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events.ToIpc.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Writer.Thms

namespace Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.ToArrow

open Silmaril.Formats Parquet ListFile.V2Plain ListFile.V2Plain.ToArrow
open Arrow.RecursiveSchema.Stream

variable {r : Root} {l : Limits} {src : Bytes} {name : String} {gs : Groups}
variable (ipc : Arrow.RecursiveSchema.Batch.Limits)

private theorem erase_groups :
    (gs.map (ToArrow.batch name)).map Events.eraseBatch = gs.map observation := by
  simp [List.map_map, Function.comp_def, erase_batch]

public theorem convert_eq (f : File l r) (admit : f.toOrigin.admitted) :
    convert r l ipc f.bytes = (Writer.emit ipc (schema f.names.outer)
      ((f.parts.map groupRows).map observation)).mapError Events.ToIpc.Error.writer := by
  have fields := Events.ToIpc.schemaOf_exact (schema := schema f.names.outer)
    (Events.declarations_signature (schema f.names.outer).fields)
  rw [convert, (project (eos f admit)).1]
  simp only [events, Events.ToIpc.emit, Events.ToIpc.emitFor, erase_groups]
  rw [show Events.ToIpc.schemaOfFor _ = _ from fields]

public theorem source_error {ps : List Pages} {e : Failure}
    (obs : Observes r l src name ps (.readError e)) :
    Exact (ToArrow.read r l src) name (ps.map groupRows) (.readError e) ∧
      convert r l ipc src = .error (.readError e ((ps.map groupRows).map observation)) := by
  have seen := project obs
  refine ⟨seen, ?_⟩
  rw [convert, seen.1, events, Events.ToIpc.emit_read_error rfl, erase_groups]

/-- The native typed reader rebuilds batches using the same ofBatch.
The field and observation fix each batch by proof irrelevance. -/
private theorem native {wire : KBytes} (cert : Writer.Readback ipc (schema name) (gs.map observation) wire) :
    Exact (Events.read ipc wire) name gs .eos := by
  obtain ⟨⟨s, start, bs, term⟩, stop, parsed, checked, fields, rows, end_, _⟩ := cert.result
  change s = schema name at fields
  subst s
  change term = .eos _ _ at end_
  subst term
  have traced := (readFor_iff.mp parsed).1
  have parts : (Events.ofTrace _ checked).batches = gs.map (ToArrow.batch name) := by
    change bs.map Completed.observed = gs.map observation at rows
    have same : bs.length = gs.length := by simpa using congrArg List.length rows
    simp only [Events.ofTrace]
    apply List.ext_getElem
    · simp [same]
    · intro i h k
      have left : i < bs.length := by simpa using h
      have right : i < gs.length := by simpa using k
      have eq : bs[i].observed = observation gs[i] := by
        have h := congrArg (fun xs => xs[i]?) rows
        simpa [left, right] using h
      simp [ToArrow.batch, eq]
  have readEq : Events.read ipc wire = events name gs .eos := by
    unfold Events.read Events.readFor
    split
    · simp_all
    · rename_i t eq
      have := Except.ok.inj (eq.symm.trans traced)
      subst t
      unfold events
      rw [← parts]
      rfl
  rw [readEq]
  exact exact_events _ _ _

public theorem readback (f : File l r) (admit : f.toOrigin.admitted) {wire : KBytes}
    (emitted : Writer.emit ipc (schema f.names.outer) ((f.parts.map groupRows).map observation) = .ok wire) :
    convert r l ipc f.bytes = .ok wire ∧
      Writer.Construction ipc (schema f.names.outer) ((f.parts.map groupRows).map observation) wire ∧
      Writer.Readback ipc (schema f.names.outer) ((f.parts.map groupRows).map observation) wire ∧
      Exact (Events.read ipc wire) f.names.outer (f.parts.map groupRows) .eos := by
  have cert := Writer.emit_readback emitted
  exact ⟨by rw [convert_eq ipc f admit, emitted]; rfl, Writer.emit_construction emitted, cert, native ipc cert⟩

public theorem short_batches (f : File l r) (admit : f.toOrigin.admitted)
    (short : ipc.schema.ipc.batches < f.metadata.rowGroups.length) :
    convert r l ipc f.bytes = .error (.writer (.batchLimit f.metadata.rowGroups.length ipc.schema.ipc.batches)) := by
  have count : ((f.parts.map groupRows).map observation).length = f.metadata.rowGroups.length := by
    simp [f.ordered.length_eq]
  rw [convert_eq ipc f admit, Writer.emit_serialize_error
    (Writer.serialize_over_batch_limit (by rwa [count])), count]
  rfl

end Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.ToArrow
