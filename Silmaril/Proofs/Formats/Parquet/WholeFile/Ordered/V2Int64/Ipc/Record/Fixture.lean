module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.ExampleInputs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Examples
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Writer.Thms
import all Silmaril.Formats.Arrow.RecursiveSchema.Batch.Writer.Defs

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.Fixture

open Silmaril.Formats
open Parquet.WholeFile.Ordered.V2Int64.Ipc
open Parquet.WholeFile.Ordered.V2Int64.Ipc.Record
open Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.Examples
open Arrow.RecursiveSchema.Binary.Stream.Writer (emit Readback emit_wire serializeBatch)

private theorem present : RequiredSlots extremes := by
  intro i req x hx
  by_cases first : i.val = 0
  · simp [fields, first] at req
  · simp [extremes, first] at hx
    rcases hx with rfl | rfl <;> rfl

private theorem slots : ∀ g ∈ [emptyGroup, extremes], RequiredSlots g := by
  intro g h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · intro _ _ _ hx; cases hx
  · exact present

private theorem budgets : Bounds caps fields [emptyGroup, extremes] := by
  refine ⟨by constructor <;> decide +kernel, by decide, ?_⟩
  intro g h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> constructor <;> decide +kernel

public theorem two_records :
    let bytes := wire fields [emptyGroup, extremes]
    emit caps (schema fields) [batch emptyGroup, batch extremes] = .ok bytes ∧ bytes.len = 720 ∧
      Readback caps ⟨[.node "n" true (.wire .int64) [], .node "r" false (.wire .int64) []]⟩
        [⟨0, []⟩, ⟨2, [[none, some (.int64 Int64.minValue)],
          [some (.int64 Int64.minValue), some (.int64 Int64.maxValue)]]⟩] bytes := by
  have ok := emit_groups slots budgets
  refine ⟨ok, ?_, (emit_wire ok).2⟩
  rw [wire_length slots budgets]
  decide +kernel

public theorem record_limits :
    let write := fun ipc => serializeBatch ipc (schema fields) (batch extremes)
    write { caps with schema.ipc.metadataBytes := 200 } = .ok (frame extremes) ∧
      write { caps with schema.ipc.metadataBytes := 199 } = .error (.ipc (.limit .metadataBytes)) ∧
      write { caps with schema.ipc.bodyBytes := 47 } = .error (.ipc (.limit .bodyBytes)) ∧
      write { caps with slots := 3 } = .error (.slots 0) ∧
      write { caps with schema.ipc.rows := 1 } = .error (.ipc (.limit .rows)) ∧
      write { caps with schema.ipc.fields := 1 } = .error (.ipc (.limit .fields)) := by
  refine ⟨serialize_record extremes present ?_, rfl, rfl, rfl, rfl, rfl⟩
  constructor <;> decide +kernel

open Silmaril.Formats.Parquet.WholeFile.Ordered
open V2Int64.Compatible.Examples (source original)
open V2Int64.Ipc.Examples (output)

public theorem original_wire :
    let s := V2Int64.Examples.schema
    let g := V2Int64.Examples.batch
    let bytes := wire s [g]
    convert V2Int64.Examples.limits output s source = .ok bytes ∧ bytes.len = 384 ∧
      Readback output (schema s) [batch g] bytes := by
  intro s g bytes
  have slots : ∀ a ∈ [g], RequiredSlots a := by intro _ _ i h; cases h
  have bounds : Bounds output s [g] := by
    refine ⟨by constructor <;> decide +kernel, by decide, ?_⟩
    intro a h
    cases List.mem_singleton.mp h
    constructor <;> decide +kernel
  have ok := emit_groups slots bounds
  refine ⟨?_, ?_, (emit_wire ok).2⟩
  · unfold convert s
    rw [original.2.2]
    exact congrArg (Except.mapError Failure.writer) ok
  · unfold bytes
    rw [wire_length slots bounds]
    decide +kernel

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.Fixture
