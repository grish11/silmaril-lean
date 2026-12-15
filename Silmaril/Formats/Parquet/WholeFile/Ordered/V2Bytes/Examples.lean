module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.ExampleBytes
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.Fixture

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Examples

/-- Original PyArrow bytes yield two distinct complete batches through EOS. -/
theorem original :
    (∃ f : File limits .compatible, f.bytes = source 0 ∧ f.metadata = metadata) ∧
      readAll limits schema (source 0) = .ok ⟨schema, ⟨[batch false, batch true], .eos⟩⟩ :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.Fixture.original

/-- The explicit REQUIRED root excludes a strict witness at these limits. -/
theorem outside_strict (f : File limits) : f.bytes ≠ source 0 :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.Fixture.outside_strict f

/-- One fewer cell than the exact group bound fails before emitting any batch. -/
theorem short_cells :
    readAll {limits with maxGroupCells := 2} schema (source 0) =
      .ok ⟨schema, ⟨[], .readError (.decode 0 .cells)⟩⟩ :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.Fixture.short_cells

/-- The synthetic mutation at byte 83 preserves the first complete batch only. -/
theorem later_error :
    readAll limits schema (source 2) = .ok ⟨schema, ⟨[batch false],
      .readError (.decode 1 (.column (.page 1 0 "b" 0 53 (.decode (some (.byteArray .nonzeroFirstPrefix))))))⟩⟩ :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.Fixture.later_error

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Examples
