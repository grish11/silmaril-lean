module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Snappy.ExampleBytes
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Snappy.Thms
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Snappy.Fixture

public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Snappy.Examples

open Silmaril.Relational

/-- The 169-byte strict file has a 93-byte chunk expanding to 89 bytes.
Both group totals agree and the source publishes all eight ordered slots. -/
theorem strict :
    (∃ f : File limits, f.bytes = source ∧ f.metadata = metadata ∧ f.Fits ⟨93, 89⟩ ∧ f.LayoutRead) ∧
    readAll limits ⟨93, 89⟩ source = .ok ⟨ToIpc.schema fields, ⟨[AlignedColumns.ofRows part], .eos⟩⟩ ∧
    (readAll limits ⟨93, 89⟩ source).collect = .ok ⟨⟨ToIpc.schema fields, part⟩, .eos⟩ :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Snappy.Fixture.strict

/-- A one-byte shortfall opens the same schema but publishes no batch. -/
theorem expanded_limit :
    readAll limits ⟨93, 88⟩ source =
      .ok ⟨ToIpc.schema fields, ⟨[], .readError (.decode 0 (.column 0 "x" .expandedLimit))⟩⟩ :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Snappy.Fixture.expanded_limit

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Snappy.Examples
