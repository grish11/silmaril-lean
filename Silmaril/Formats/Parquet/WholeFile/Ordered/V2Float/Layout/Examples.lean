module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Float.Layout.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Float.Layout.ExampleBytes
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Float.Layout.Fixture

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Float.Layout.Examples

open V2Float.Examples
open V2Float.Examples renaming schema → expected

/-- Both touching chunks of the unchanged PyArrow file satisfy independent layout. -/
theorem original :
    (∃ f : File limits .compatible, f.bytes = source false ∧ f.metadata = metadata ∧ f.Geometry ∧ f.LocalLayout) ∧
    Layout.check limits expected (source false) = true ∧
    readAll limits expected (source false) = .ok ⟨expected, ⟨[batch false, batch true], .eos⟩⟩ :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Float.Layout.Fixture.original

/-- The synthetic one-byte mutation preserves complete batched EOS but violates layout. -/
theorem wrong_total :
    shortSource.toList = (source false).toList.set 205 66 ∧
    (∃ f : File limits .compatible, f.bytes = shortSource ∧ f.metadata = shortMetadata ∧ ¬ f.LocalLayout) ∧
    Layout.check limits expected shortSource = false ∧
    readAll limits expected shortSource = readAll limits expected (source false) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Float.Layout.Fixture.wrong_total

/-- The extra footer check alone does not reject a short second-page lane section. -/
theorem bad_lanes :
    Layout.check limits expected (source true) = true ∧
    readAll limits expected (source true) = .ok ⟨expected, ⟨[batch false],
      .readError (.decode 1 (.column (.page 1 0 "f" 0 38 (.decode (.float (.scalar .truncated))))))⟩⟩ :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Float.Layout.Fixture.bad_lanes

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Float.Layout.Examples
