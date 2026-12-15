module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible.Examples
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Examples
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Fixture

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Examples

def output : Arrow.RecursiveSchema.Binary.Stream.Limits :=
  { slots := 6
    schema := { depth := 1, ipc := { fields := 1, rows := 6, batches := 1, bodyBytes := 56, metadataBytes := 152 } } }

/-- The unmodified 182-byte PyArrow file emits one checked nullable INT64
batch with four negative values below the INT32 range and two nulls. -/
theorem writer_file :
    ∃ bytes, convert V2Int64.Examples.limits output V2Int64.Examples.schema Compatible.Examples.source = .ok bytes ∧
      bytes.len = 384 ∧ Arrow.RecursiveSchema.Binary.Stream.Writer.Readback output
        (schema V2Int64.Examples.schema) [batch V2Int64.Examples.batch] bytes :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.writer_file

/-- The strict file produces the identical result for every writer limit. -/
theorem strict_eq (ipc : Arrow.RecursiveSchema.Binary.Stream.Limits) :
    convert V2Int64.Examples.limits ipc V2Int64.Examples.schema V2Int64.Examples.source =
      convert V2Int64.Examples.limits ipc V2Int64.Examples.schema Compatible.Examples.source := by
  simp only [convert, V2Int64.Examples.strict.2.1, Compatible.Examples.original.2.2]

theorem body_refused :
    convert V2Int64.Examples.limits { output with schema.ipc.bodyBytes := 55 }
      V2Int64.Examples.schema Compatible.Examples.source =
        .error (.writer (.batch 0 (.ipc (.limit .bodyBytes)))) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.body_refused

theorem source_refused :
    convert { V2Int64.Examples.limits with column.maxRows := 5 } output
      V2Int64.Examples.schema V2Int64.Examples.source =
        .error (.source (.decode 0 (.column (.column 0 0 "n" (.rowLimit 5 6))))) :=
  read_error V2Int64.Examples.too_few_rows

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Examples
