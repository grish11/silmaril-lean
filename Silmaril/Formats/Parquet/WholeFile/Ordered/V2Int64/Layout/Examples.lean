module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Layout.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Layout.ExampleBytes
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Layout.Fixture

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Layout.Examples

open V2Int64.Examples (limits batch)

/-- The unchanged strict file passes layout and yields the original six-slot batch. -/
theorem original :
    Layout.check limits V2Int64.Examples.schema V2Int64.Examples.source = true ∧
    (∃ f : File limits, f.bytes = V2Int64.Examples.source ∧ f.LocalLayout) ∧
    readAll limits V2Int64.Examples.schema V2Int64.Examples.source = .ok ⟨V2Int64.Examples.schema, ⟨[batch], .eos⟩⟩ :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Layout.Fixture.original

/-- The same batch reaches EOS when the optional stored group total is 47.
The original header and body each occupy 24 bytes, so layout refuses. -/
theorem wrong_total :
    source.toList = V2Int64.Examples.source.toList.set 106 94 ∧
    (∃ f : File limits, f.bytes = source ∧ f.metadata = metadata ∧ ¬ f.LocalLayout) ∧
    Layout.check limits V2Int64.Examples.schema source = false ∧
    readAll limits V2Int64.Examples.schema source = .ok ⟨V2Int64.Examples.schema, ⟨[batch], .eos⟩⟩ :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Layout.Fixture.wrong_total

/-- Required or zero-slot pages need no RLE tag. A positive optional
slot count needs it regardless of the number of present values. -/
theorem used_levels (n : Nat) :
    Covers .required n [5] ∧ Covers .optional 0 [5] ∧ ¬ Covers .optional (n + 1) [5] ∧
      ¬ Covers .optional 0 [] := by simp [Covers]

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Layout.Examples
