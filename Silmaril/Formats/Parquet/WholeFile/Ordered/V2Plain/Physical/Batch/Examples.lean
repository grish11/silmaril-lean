module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Examples
import all Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Examples
import all Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Examples

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Examples

open Silmaril.Relational RecursiveSchema
open Tree.Physical.Rows.Events (Signature readProjected eraseBatch)
open Tree.Physical.Rows.Events.ToIpc (ipcObservation)
open Arrow.RecursiveSchema.Stream.Events.ToIpc (schemaOfFor)

def repeatBinary (s : Signature) : Scan.Projection s :=
  if h : s.width = 2 then
    ⟨3, fun j => if j.val = 1 then ⟨0, by omega⟩ else ⟨1, by omega⟩⟩
  else Scan.Projection.id s

variable {opened : Tree.Physical.Source limits.snapshot source}

private theorem mixed_inputs
    (admitted : Tree.Physical.openFile limits.snapshot source = .ok opened)
    (flat : opened.schema.schema.fields = Physical.Batch.fields schema)
    (checked : ∃ result, Tree.Physical.Rows.readGroupChecked opened.schema physicalCaps 0 = .ok result)
    (select : (s : Signature) → Scan.Projection s) :
    let q := Physical.Batch.request (select (Physical.Batch.signature schema))
    ∃ events, readProjected limits.snapshot physicalCaps source select = .ok events ∧
      events.2.termination = .eos ∧ schemaOfFor events.1 = Binary.schema q ∧
      events.2.batches.map (ipcObservation ∘ eraseBatch) = [Binary.batch q columns] := by
  obtain ⟨bytes, footer, _, _⟩ := Physical.Batch.snapshot_exact (file := mixed) opened
  apply Physical.Batch.writer_inputs (file := mixed) admitted flat _ _ select
  · intro g mem i
    cases List.mem_singleton.mp mem
    rcases ordinal i with rfl | rfl
    · exact bounds bytes footer false
    · exact bounds bytes footer true
  · intro n hn
    change n < 1 at hn
    cases Nat.lt_one_iff.mp hn
    exact checked

/-- On the unchanged mixed file, a checked open and group suffice for
the repeated b,y,b input. No row or IPC payload equality is assumed. -/
theorem mixed_repeated_inputs
    (admitted : Tree.Physical.openFile limits.snapshot source = .ok opened)
    (flat : opened.schema.schema.fields = Physical.Batch.fields schema)
    (checked : ∃ result, Tree.Physical.Rows.readGroupChecked opened.schema physicalCaps 0 = .ok result) :
    ∃ events, readProjected limits.snapshot physicalCaps source repeatBinary = .ok events ∧
      events.2.termination = .eos ∧
      (schemaOfFor events.1).fields = [.node "b" true .binary [], .node "y" true (.wire .int32) [],
        .node "b" true .binary []] ∧
      events.2.batches.map (ipcObservation ∘ eraseBatch) =
        [⟨2, [[none, some (.int32 5), none], [some (.binary []), none, some (.binary [])]]⟩] := by
  obtain ⟨events, read, eos, fields, batches⟩ := mixed_inputs admitted flat checked repeatBinary
  exact ⟨events, read, eos, congrArg (·.fields) fields, batches⟩

/-- An empty target schema still contributes one batch of two empty rows. -/
theorem mixed_empty_inputs
    (admitted : Tree.Physical.openFile limits.snapshot source = .ok opened)
    (flat : opened.schema.schema.fields = Physical.Batch.fields schema)
    (checked : ∃ result, Tree.Physical.Rows.readGroupChecked opened.schema physicalCaps 0 = .ok result) :
    ∃ events, readProjected limits.snapshot physicalCaps source (fun _ => ⟨0, Fin.elim0⟩) = .ok events ∧
      events.2.termination = .eos ∧ (schemaOfFor events.1).fields = [] ∧
      events.2.batches.map (ipcObservation ∘ eraseBatch) = [⟨2, [[], []]⟩] := by
  obtain ⟨events, read, eos, fields, batches⟩ := mixed_inputs admitted flat checked (fun _ => ⟨0, Fin.elim0⟩)
  exact ⟨events, read, eos, congrArg (·.fields) fields, batches⟩

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Examples
