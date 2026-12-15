module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.ExampleInputs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Examples
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.Fixture

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.Examples

open Arrow.RecursiveSchema.Binary.Stream.Writer (emit Readback serializeBatch)
open V2Int64.Compatible.Examples (source)
open V2Int64.Ipc.Examples (output)

/-- A real empty batch precedes the nullable and required signed extrema. -/
theorem two_records :
    let bytes := wire fields [emptyGroup, extremes]
    emit caps (schema fields) [batch emptyGroup, batch extremes] = .ok bytes ∧ bytes.len = 720 ∧
      Readback caps ⟨[.node "n" true (.wire .int64) [], .node "r" false (.wire .int64) []]⟩
        [⟨0, []⟩, ⟨2, [[none, some (.int64 Int64.minValue)],
          [some (.int64 Int64.minValue), some (.int64 Int64.maxValue)]]⟩] bytes :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.Fixture.two_records

/-- The record alone needs 200 metadata bytes. The two named fields require
240 schema metadata bytes. Each of the short record limits returns an error. -/
theorem record_limits :
    let write := fun ipc => serializeBatch ipc (schema fields) (batch extremes)
    write { caps with schema.ipc.metadataBytes := 200 } = .ok (frame extremes) ∧
      write { caps with schema.ipc.metadataBytes := 199 } = .error (.ipc (.limit .metadataBytes)) ∧
      write { caps with schema.ipc.bodyBytes := 47 } = .error (.ipc (.limit .bodyBytes)) ∧
      write { caps with slots := 3 } = .error (.slots 0) ∧
      write { caps with schema.ipc.rows := 1 } = .error (.ipc (.limit .rows)) ∧
      write { caps with schema.ipc.fields := 1 } = .error (.ipc (.limit .fields)) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.Fixture.record_limits

/-- On the unchanged 182-byte file the general theorem determines the exact
canonical stream. The strict file gives the same bytes by `Ipc.Examples.strict_eq`. -/
theorem original_wire :
    let s := V2Int64.Examples.schema
    let g := V2Int64.Examples.batch
    let bytes := wire s [g]
    convert V2Int64.Examples.limits output s source = .ok bytes ∧ bytes.len = 384 ∧
      Readback output (schema s) [batch g] bytes :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.Fixture.original_wire

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.Examples
