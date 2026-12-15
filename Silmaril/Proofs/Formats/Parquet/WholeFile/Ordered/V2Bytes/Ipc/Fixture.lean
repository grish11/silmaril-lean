module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Ipc.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Examples
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.Ipc.Source
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.Ipc.Bounds
import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Writer.Thms
import all Silmaril.Formats.Arrow.RecursiveSchema.Batch.Writer.Defs

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.Ipc.Fixture

open Silmaril.Formats
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Ipc
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Examples (limits source)
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Examples renaming schema → expected, batch → sourceBatch
open Arrow.RecursiveSchema.Binary.Stream.Writer (Readback emit_wire)

public theorem original :
    let output : Arrow.RecursiveSchema.Binary.Stream.Limits :=
      { slots := 3
        schema := { depth := 1, ipc := { batches := 2, fields := 1, rows := 3, metadataBytes := 168, bodyBytes := 32 } } }
    let bytes := wire [sourceBatch false, sourceBatch true]
    convert limits output expected (source 0) = .ok bytes ∧
      bytes.len = 584 ∧ Readback output ⟨[.node "b" true .binary []]⟩
        [⟨3, [[some (.binary [255, 97])], [none], [some (.binary [255, 98])]]⟩,
         ⟨3, [[some (.binary [128, 97])], [none], [some (.binary [128, 98])]]⟩] bytes := by
  intro output bytes
  have caps : Bounds output [sourceBatch false, sourceBatch true] := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
    intro g mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> constructor <;> decide +kernel
  have written := emit caps (by intro g _ i req; cases req)
  refine ⟨?_, ?_, (emit_wire written).2⟩
  · unfold convert
    rw [Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Examples.original.2]
    exact congrArg (Except.mapError Failure.writer) written
  · unfold bytes
    rw [wire_length caps (by intro g _ i req; cases req)]
    decide +kernel

public theorem short_body :
    let output : Arrow.RecursiveSchema.Binary.Stream.Limits :=
      { slots := 3
        schema := { depth := 1, ipc := { batches := 2, fields := 1, rows := 3, metadataBytes := 168, bodyBytes := 31 } } }
    convert limits output expected (source 0) = .error (.writer (.batch 0 (.ipc (.limit .bodyBytes)))) := by
  intro output
  unfold convert
  rw [Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Examples.original.2]
  rfl

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.Ipc.Fixture
