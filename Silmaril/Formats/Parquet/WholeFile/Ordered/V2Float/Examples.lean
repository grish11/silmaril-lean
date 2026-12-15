module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Float.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Float.ExampleBytes
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Float.Fixture

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Float.Examples

/-- Original PyArrow bytes yield two distinct complete batches through EOS. -/
theorem original :
    (∃ f : File limits .compatible, f.bytes = source false ∧ f.metadata = metadata ∧
      ∃ h : f.schema = schema, h ▸ f.groups = [batch false, batch true]) ∧
      readAll limits schema (source false) = .ok ⟨schema, ⟨[batch false, batch true], .eos⟩⟩ :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Float.Fixture.original

/-- The explicit REQUIRED root excludes a strict witness at these limits. -/
theorem outside_strict (f : File limits) : f.bytes ≠ source false :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Float.Fixture.outside_strict f

/-- One fewer cell than the exact group bound fails before emitting any batch. -/
theorem short_cells :
    readAll {limits with maxGroupCells := 2} schema (source false) =
      .ok ⟨schema, ⟨[], .readError (.decode 0 .cells)⟩⟩ :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Float.Fixture.short_cells

/-- The synthetic second-page mask needs three words but receives only two.
The stream preserves exactly the first complete group and reports the second header. -/
theorem later_error :
    readAll limits schema (source true) = .ok ⟨schema, ⟨[batch false],
      .readError (.decode 1 (.column (.page 1 0 "f" 0 38 (.decode (.float (.scalar .truncated))))))⟩⟩ :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Float.Fixture.later_error

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Float.Examples
