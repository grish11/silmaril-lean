module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.ExampleBytes
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Fixture

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Examples

/-- Exact ordered readback of the strict 117-byte file, including both nulls. -/
theorem strict :
    (∃ f : File limits, f.bytes = source ∧ f.metadata = metadata) ∧
      readAll limits schema source = .ok ⟨schema, ⟨[batch], .eos⟩⟩ ∧
      (readAll limits schema source).collect = .ok ⟨⟨schema, batch.toRows⟩, .eos⟩ :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Fixture.strict

/-- Reducing the column limit by one yields an indexed failure before any batch. -/
theorem too_few_rows :
    readAll {limits with column.maxRows := 5} schema source =
      .ok ⟨schema, ⟨[], .readError (.decode 0 (.column (.column 0 0 "n" (.rowLimit 5 6))))⟩⟩ :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Fixture.too_few_rows

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Examples
