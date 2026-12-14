module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Examples
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Join.Examples
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Writer.Thms
import all Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open.Examples
import all Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Examples
import all Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Examples

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Relational
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Examples

private def ipc : Arrow.RecursiveSchema.Binary.Stream.Limits :=
  { slots := 4
    schema := { depth := 1, ipc := { batches := 1, fields := 2, rows := 2, metadataBytes := 240, bodyBytes := 40 } } }

private theorem size (q : Scan.Projection Examples.schema) {output : Arrow.RecursiveSchema.Binary.Stream.Limits}
    (caps : Bounds output q mixed.groups) :
    let cs := Binary.Writer.columns q Examples.columns
    (wire q mixed.groups).len = 8 + schemaSize q + (8 + metadataSize cs + (cs.map Column.extent).sum) + 8 := by
  have len := (Binary.Readback.open_file mixed q caps).2.1
  have mem : Examples.columns ∈ mixed.groups := List.mem_cons_self
  have record := (frame_record mixed q Examples.columns mem (caps.records _ mem)).2
  change (header q).len + ((frame Examples.columns.rowCount (Binary.Writer.columns q Examples.columns)).len + 8) = _
  erw [len, record]
  exact (Nat.add_assoc _ _ _).symm

private theorem bounds : Bounds ipc reversed mixed.groups := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro g mem
  cases List.mem_singleton.mp mem
  constructor <;> decide +kernel

open RecursiveSchema.Tree.Physical.Rows.Events.ToIpc (convert)

public theorem mixed_ipc :
    let output : Arrow.RecursiveSchema.Binary.Stream.Limits :=
      { slots := 4
        schema := { depth := 1, ipc := { batches := 1, fields := 2, rows := 2, metadataBytes := 240, bodyBytes := 40 } } }
    ∃ bytes, convert limits.snapshot physicalCaps output source (fun s => ⟨s.width, Fin.rev⟩) = .ok bytes ∧
      bytes.len = 520 ∧ Arrow.RecursiveSchema.Binary.Stream.Writer.Readback output
        ⟨[.node "b" true .binary [], .node "y" true (.wire .int32) []]⟩
        [⟨2, [[none, some (.int32 5)], [some (.binary []), none]]⟩] bytes := by
  obtain ⟨emitted, recovered⟩ := Binary.Readback.convert_file mixed eligible (fun s => ⟨s.width, Fin.rev⟩) bounds
  refine ⟨wire reversed mixed.groups, emitted, ?_, recovered⟩
  rw [size reversed bounds]
  decide +kernel

public theorem mixed_empty_ipc :
    let output : Arrow.RecursiveSchema.Binary.Stream.Limits :=
      { slots := 0
        schema := { depth := 0, ipc := { batches := 1, fields := 0, rows := 2, metadataBytes := 104, bodyBytes := 0 } } }
    ∃ bytes, convert limits.snapshot physicalCaps output source (fun _ => ⟨0, Fin.elim0⟩) = .ok bytes ∧
      bytes.len = 200 ∧ Arrow.RecursiveSchema.Binary.Stream.Writer.Readback output ⟨[]⟩ [⟨2, [[], []]⟩] bytes := by
  intro output
  let q : Scan.Projection Examples.schema := ⟨0, Fin.elim0⟩
  have caps : Bounds output q mixed.groups := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
    intro g mem
    cases List.mem_singleton.mp mem
    constructor <;> decide +kernel
  obtain ⟨emitted, recovered⟩ := Binary.Readback.convert_file mixed eligible (fun _ => ⟨0, Fin.elim0⟩) caps
  refine ⟨wire q mixed.groups, emitted, ?_, recovered⟩
  rw [size q caps]
  decide +kernel

public theorem mixed_body_refused :
    let output : Arrow.RecursiveSchema.Binary.Stream.Limits :=
      { slots := 4
        schema := { depth := 1, ipc := { batches := 1, fields := 2, rows := 2, metadataBytes := 240, bodyBytes := 39 } } }
    convert limits.snapshot physicalCaps output
      source (fun s => ⟨s.width, Fin.rev⟩) = .error (.writer (.batch 0 (.ipc (.limit .bodyBytes)))) := by
  dsimp only
  rw [mixed_reordered_convert]
  rfl

open Arrow.RecursiveSchema.Binary.Stream.Writer (emit Readback)

public theorem repeated_groups :
    let q : Scan.Projection Binary.Examples.sourceSchema := ⟨2, fun _ => ⟨0, by decide⟩⟩
    let groups := [⟨0, fun _ => [], fun _ => rfl⟩, Binary.Examples.slots]
    let output : Arrow.RecursiveSchema.Binary.Stream.Limits :=
      { slots := 6
        schema := { depth := 1, ipc := { batches := 2, fields := 2, rows := 3, metadataBytes := 240, bodyBytes := 64 } } }
    let inputs := groups.map (Binary.batch q)
    let bytes := Binary.Writer.wire q groups
    emit output (Binary.schema q) inputs = .ok bytes ∧
      Readback output ⟨[.node "b" true .binary [], .node "b" true .binary []]⟩
        [⟨0, []⟩, ⟨3, [[none, none], [some (.binary []), some (.binary [])],
          [some (.binary [255, 0, 128]), some (.binary [255, 0, 128])]]⟩] bytes ∧
      emit { output with schema.ipc.batches := 1 } (Binary.schema q) inputs = .error (.batchLimit 2 1) := by
  intro q groups output inputs bytes
  have present : ∀ g ∈ groups, Binary.RequiredSlots q g := by
    intro g _ j required
    cases required
  have caps : Bounds output q groups := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
    intro g mem
    simp only [groups, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> constructor <;> decide +kernel
  have written := Binary.Readback.emit_groups q present caps
  exact ⟨written, (Arrow.RecursiveSchema.Binary.Stream.Writer.emit_wire written).2, rfl⟩

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer
