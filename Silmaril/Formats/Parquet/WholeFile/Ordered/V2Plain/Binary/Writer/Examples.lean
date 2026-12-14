module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Join.Examples
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Examples
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer.Mixed

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Examples

open RecursiveSchema.Tree.Physical.Rows.Events.ToIpc (convert)

/-- The unchanged 154-byte file converts in b,y order. The native
reader recovers both fields, both rows and strict EOS. -/
theorem mixed_ipc :
    let output : Arrow.RecursiveSchema.Binary.Stream.Limits :=
      { slots := 4
        schema := { depth := 1, ipc := { batches := 1, fields := 2, rows := 2, metadataBytes := 240, bodyBytes := 40 } } }
    ∃ bytes, convert limits.snapshot physicalCaps output source (fun s => ⟨s.width, Fin.rev⟩) = .ok bytes ∧
      bytes.len = 520 ∧ Arrow.RecursiveSchema.Binary.Stream.Writer.Readback output
        ⟨[.node "b" true .binary [], .node "y" true (.wire .int32) []]⟩
        [⟨2, [[none, some (.int32 5)], [some (.binary []), none]]⟩] bytes :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer.mixed_ipc

/-- At zero depth, slots and body budget the empty projection retains both rows. -/
theorem mixed_empty_ipc :
    let output : Arrow.RecursiveSchema.Binary.Stream.Limits :=
      { slots := 0
        schema := { depth := 0, ipc := { batches := 1, fields := 0, rows := 2, metadataBytes := 104, bodyBytes := 0 } } }
    ∃ bytes, convert limits.snapshot physicalCaps output source (fun _ => ⟨0, Fin.elim0⟩) = .ok bytes ∧
      bytes.len = 200 ∧ Arrow.RecursiveSchema.Binary.Stream.Writer.Readback output ⟨[]⟩ [⟨2, [[], []]⟩] bytes :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer.mixed_empty_ipc

/-- Reducing only the body budget by one byte refuses the first record. -/
theorem mixed_body_refused :
    let output : Arrow.RecursiveSchema.Binary.Stream.Limits :=
      { slots := 4
        schema := { depth := 1, ipc := { batches := 1, fields := 2, rows := 2, metadataBytes := 240, bodyBytes := 39 } } }
    convert limits.snapshot physicalCaps output
      source (fun s => ⟨s.width, Fin.rev⟩) = .error (.writer (.batch 0 (.ipc (.limit .bodyBytes)))) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer.mixed_body_refused

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Examples
