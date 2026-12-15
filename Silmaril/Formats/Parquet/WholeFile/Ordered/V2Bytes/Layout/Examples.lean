module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Layout.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Layout.ExampleBytes
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.Layout.Fixture

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Layout.Examples

open V2Bytes.Examples
open V2Bytes.Examples renaming schema → expected

/-- Both touching chunks of the unchanged PyArrow file satisfy independent layout. -/
theorem original :
    (∃ f : File limits .compatible, f.bytes = source 0 ∧ f.metadata = metadata ∧ f.Geometry ∧ f.LocalLayout) ∧
    Layout.check limits expected (source 0) = true ∧
    readAll limits expected (source 0) = .ok ⟨expected, ⟨[batch false, batch true], .eos⟩⟩ :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.Layout.Fixture.original

/-- The synthetic one-byte mutation preserves complete batched EOS but violates layout. -/
theorem wrong_total :
    shortSource.toList = (source 0).toList.set 239 96 ∧
    (∃ f : File limits .compatible, f.bytes = shortSource ∧ f.metadata = shortMetadata ∧ ¬ f.LocalLayout) ∧
    Layout.check limits expected shortSource = false ∧
    readAll limits expected shortSource = readAll limits expected (source 0) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.Layout.Fixture.wrong_total

/-- The extra footer check alone does not reject a corrupt second-page prefix. -/
theorem bad_prefix :
    Layout.check limits expected (source 2) = true ∧
    readAll limits expected (source 2) = .ok ⟨expected, ⟨[batch false],
      .readError (.decode 1 (.column (.page 1 0 "b" 0 53 (.decode (some (.byteArray .nonzeroFirstPrefix))))))⟩⟩ :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.Layout.Fixture.bad_prefix

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Layout.Examples
