module

public import Silmaril.Formats.Parquet.Footer.Defs
public import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Defs
import Silmaril.Formats.Parquet.Footer.Thms
import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Thms

public section

namespace Silmaril.Formats.Parquet.Footer

/-- Framing and the exact Compact slice determine the public footer
before validation or the construction of any snapshot cache. -/
theorem readFooter_flat_wire {limits : Limits} {types : List String → FlatType}
    {bytes : Bytes} {span : Span} {metadata : Metadata}
    (framed : Framed limits.maxFooterBytes bytes span)
    (wire : Wire.FlatMetadataWire types
      ⟨fileBytes bytes span.start span.stop, limits.compact, limits.varintMode⟩ 0 (footerLength bytes) metadata) :
    readFooter limits bytes = .ok (span, metadata) :=
  readFooter_ok_iff.mpr ⟨framed, _, framed_slice framed, Wire.readMetadataPrefix_flat wire⟩

end Silmaril.Formats.Parquet.Footer
