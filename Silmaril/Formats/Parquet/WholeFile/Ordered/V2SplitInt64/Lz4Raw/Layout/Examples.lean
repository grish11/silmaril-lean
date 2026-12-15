module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Layout.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Layout.ExampleBytes
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Layout.Fixture

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Layout.Examples

open V2SplitInt64.Lz4Raw.Examples
open V2SplitInt64.Lz4Raw.Examples renaming schema → expected

/-- Both touching chunks of the unchanged PyArrow file satisfy independent layout. -/
theorem original :
    (∃ f : File limits .compatible, f.bytes = source false ∧ f.metadata = metadata ∧
      f.schema = expected ∧ f.toOrigin.Geometry ∧ f.toOrigin.LocalLayout) ∧
    Layout.check limits expected (source false) = true ∧
    readAll limits expected (source false) = .ok ⟨expected, ⟨[batch false, batch true], .eos⟩⟩ :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Layout.Fixture.original

/-- Synthetic footer records only. Reversing the touching spans and omitting
a stored total is permitted. Reusing the same positive interval is refused. -/
theorem footer_positions :
    Layout.groupsOK limits (source false) 86 [{ rg true with totalCompressedSize := none }, rg false] = true ∧
      Layout.groupsOK limits (source false) 86 [rg false, rg false] = false :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Layout.Fixture.positions

/-- Shortening either group total by one byte preserves the entire stream but violates layout. -/
theorem wrong_total (compressed : Bool) :
    (shortSource compressed).toList = (source false).toList.set (if compressed then 219 else 213) 82 ∧
    (∃ f : File limits .compatible, f.bytes = shortSource compressed ∧ f.metadata = shortMetadata compressed ∧
      f.schema = expected ∧ ¬ f.toOrigin.LocalLayout) ∧
    Layout.check limits expected (shortSource compressed) = false ∧
    readAll limits expected (shortSource compressed) = readAll limits expected (source false) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Layout.Fixture.wrong_total compressed

/-- The synthetic derivative retains independent original-frame geometry.
This certificate makes no claim that the raw suffix matches its mask. -/
theorem bad_certificate :
    ∃ o : Origin limits .compatible, o.bytes = source true ∧ o.metadata = metadata ∧
      o.schema = expected ∧ o.Geometry ∧ o.LocalLayout :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Layout.Fixture.bad_certificate

/-- The header and footer comparison alone does not reject a short second-page lane section. -/
theorem bad_lanes :
    Layout.check limits expected (source true) = true ∧
    readAll limits expected (source true) = .ok ⟨expected, ⟨[batch false],
      .readError (.decode 1 (.column (.page 1 0 "i" 0 44 (.decode (.split (.scalar .truncated))))))⟩⟩ :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Layout.Fixture.bad_lanes

/-- Despite the passing layout check, neither root grammar admits a
file witness for this schema and the corrupted page bytes. -/
theorem bad_lanes_unwitnessed {r : Root} (f : File limits r) (fields : f.schema = expected) :
    f.bytes ≠ source true := by
  intro same
  exact Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Layout.Fixture.unwitnessed f fields same

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Layout.Examples
