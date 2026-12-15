module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Layout.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.ExampleBytes
public import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Fixed.Totals.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Layout.Fixture

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Layout.Examples

open V2SplitFixed.Examples
open Footer.Wire.Fixed.Totals
open V2SplitFixed.Examples renaming schema → expected

/-- Both touching chunks of the unchanged PyArrow file satisfy independent layout. -/
theorem original :
    (∃ f : File limits .compatible, f.bytes = source false ∧ f.metadata = metadata ∧ f.Geometry ∧ f.LocalLayout) ∧
    Layout.check limits expected (source false) = true ∧
    readAll limits expected (source false) = .ok ⟨expected, ⟨[batch false, batch true], .eos⟩⟩ :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Layout.Fixture.original

/-- Synthetic footer records only. Reversing the touching spans and omitting
a stored total is permitted. Reusing the same positive interval is refused. -/
theorem footer_positions :
    Layout.footerOK expected 68 [{ rg true with totalCompressedSize := none }, rg false] = true ∧
      Layout.footerOK expected 68 [rg false, rg false] = false := by
  decide +kernel

/-- Shortening either group total by one byte preserves the entire stream but violates layout. -/
theorem wrong_total (stored : Bool) :
    (shortSource stored).toList = (source false).toList.set (if stored then 203 else 197) 62 ∧
    (∃ f : File limits .compatible, f.bytes = shortSource stored ∧ f.metadata = shortMetadata stored ∧ ¬ f.LocalLayout) ∧
    Layout.check limits expected (shortSource stored) = false ∧
    readAll limits expected (shortSource stored) = readAll limits expected (source false) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Layout.Fixture.wrong_total stored

/-- The extra footer check alone does not reject a short second-page lane section. -/
theorem bad_lanes :
    Layout.check limits expected (source true) = true ∧
    readAll limits expected (source true) = .ok ⟨expected, ⟨[batch false],
      .readError (.decode 1 (.column (.page 1 0 "f" 0 36 (.decode (.split (.scalar .truncated))))))⟩⟩ :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Layout.Fixture.bad_lanes

/-- Despite the passing footer check, neither root grammar admits a
file witness for this schema and the corrupted page bytes. -/
theorem bad_lanes_unwitnessed {r : Root} (f : File limits r) (fields : f.schema = expected) :
    f.bytes ≠ source true := by
  intro same
  have clash := f.readAll_eos.1.symm.trans ((congrArg₂ (readAll limits) fields same).trans bad_lanes.2)
  cases congrArg (fun t => t.2.termination) (Except.ok.inj clash)

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Layout.Examples
