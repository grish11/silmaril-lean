module

public import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Fixed.Totals.Defs
import Silmaril.Proofs.Formats.Parquet.Footer.Metadata.Wire.Fixed.Totals

public section

namespace Silmaril.Formats.Parquet.Footer.Wire.Fixed.Totals

/-- Independent original-byte footer evidence after either synthetic edit.
Semantic validation of the footer does not compare the group total to its column sum. -/
theorem witness (stored : Bool) :
    Framed 177 (shortSource stored) ⟨68, 245⟩ ∧
    MetadataWire .compatible ⟨fileBytes (shortSource stored) 68 245, {}, .canonical⟩
      0 (footerLength (shortSource stored)) (shortMetadata stored) ∧
    Valid 68 32 (shortMetadata stored) :=
  Proofs.Formats.Parquet.Footer.Wire.Fixed.Totals.witness stored

end Silmaril.Formats.Parquet.Footer.Wire.Fixed.Totals
