module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Double.Layout.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Double.Layout.ExampleBytes
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Layout.Fixture

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Double.Layout.Examples

open V2Double.Examples
open V2Double.Examples renaming schema → expected

/-- Both touching chunks of the unchanged PyArrow file satisfy independent layout. -/
theorem original :
    (∃ f : File limits .compatible, f.bytes = source false ∧ f.metadata = metadata ∧ f.Geometry ∧ f.LocalLayout) ∧
    Layout.check limits expected (source false) = true ∧
    readAll limits expected (source false) = .ok ⟨expected, ⟨[batch false, batch true], .eos⟩⟩ :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Layout.Fixture.original

/-- Shortening either group total by one byte preserves the entire stream but violates layout. -/
theorem wrong_total (stored : Bool) :
    (shortSource stored).toList = (source false).toList.set (if stored then 221 else 215) 82 ∧
    (∃ f : File limits .compatible, f.bytes = shortSource stored ∧ f.metadata = shortMetadata stored ∧ ¬ f.LocalLayout) ∧
    Layout.check limits expected (shortSource stored) = false ∧
    readAll limits expected (shortSource stored) = readAll limits expected (source false) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Layout.Fixture.wrong_total stored

/-- The extra footer check alone does not reject a short second-page lane section. -/
theorem bad_lanes :
    Layout.check limits expected (source true) = true ∧
    readAll limits expected (source true) = .ok ⟨expected, ⟨[batch false],
      .readError (.decode 1 (.column (.page 1 0 "d" 0 46 (.decode (.split (.scalar .truncated))))))⟩⟩ :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Layout.Fixture.bad_lanes

/-- Despite the passing footer check, neither root grammar admits a
file witness for this schema and the corrupted page bytes. -/
theorem bad_lanes_unwitnessed {r : Root} (f : File limits r) (fields : f.schema = expected) :
    f.bytes ≠ source true := by
  intro same
  have clash := f.readAll_eos.1.symm.trans ((congrArg₂ (readAll limits) fields same).trans bad_lanes.2)
  cases congrArg (fun t => t.2.termination) (Except.ok.inj clash)

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Double.Layout.Examples
