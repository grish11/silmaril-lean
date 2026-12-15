module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Join.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open.Examples
import all Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open.Examples
import all Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch.Examples
import all Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Examples

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Examples

open RecursiveSchema
open Tree.Physical.Rows.Events (readProjected eraseBatch)
open Tree.Physical.Rows.Events.ToIpc (convert ipcObservation)
open Arrow.RecursiveSchema.Stream.Events.ToIpc (schemaOfFor)

/-- Actual b,y,b EOS from the unchanged 154-byte file. -/
theorem mixed_repeated_eos :
    ∃ events, readProjected limits.snapshot physicalCaps source repeatBinary = .ok events ∧
      events.2.termination = .eos ∧
      schemaOfFor events.1 = ⟨[.node "b" true .binary [], .node "y" true (.wire .int32) [],
        .node "b" true .binary []]⟩ ∧
      events.2.batches.map (ipcObservation ∘ eraseBatch) =
        [⟨2, [[none, some (.int32 5), none], [some (.binary []), none, some (.binary [])]]⟩] :=
  Physical.Join.writer_inputs eligible repeatBinary

/-- Zero target fields retain both original rows. -/
theorem mixed_empty_eos :
    ∃ events, readProjected limits.snapshot physicalCaps source (fun _ => ⟨0, Fin.elim0⟩) = .ok events ∧
      events.2.termination = .eos ∧ schemaOfFor events.1 = ⟨[]⟩ ∧
      events.2.batches.map (ipcObservation ∘ eraseBatch) = [⟨2, [[], []]⟩] :=
  Physical.Join.writer_inputs eligible (fun _ => ⟨0, Fin.elim0⟩)

/-- The converter on b,y has precisely the native writer's result. -/
theorem mixed_reordered_convert (ipc : Arrow.RecursiveSchema.Binary.Stream.Limits) :
    convert limits.snapshot physicalCaps ipc source (fun s => ⟨s.width, Fin.rev⟩) =
      (Arrow.RecursiveSchema.Binary.Stream.Writer.emit ipc
        ⟨[.node "b" true .binary [], .node "y" true (.wire .int32) []]⟩
        [⟨2, [[none, some (.int32 5)], [some (.binary []), none]]⟩]).mapError
          Tree.Physical.Rows.Events.ToIpc.Error.writer :=
  Physical.Join.convert_eq eligible (fun s => ⟨s.width, Fin.rev⟩) ipc

/-- A zero-batch writer budget refuses even the empty selection. -/
theorem mixed_empty_refused :
    convert limits.snapshot physicalCaps { schema := { ipc := { batches := 0 } } } source
      (fun _ => ⟨0, Fin.elim0⟩) = .error (.writer (.batchLimit 1 0)) :=
  Physical.Join.batch_limit eligible _ (by decide)

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Examples
