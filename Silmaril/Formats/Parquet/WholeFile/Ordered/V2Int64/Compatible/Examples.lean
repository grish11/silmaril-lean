module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible.ExampleBytes
public import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Compatible.Thms
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible.Footer
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible.Fixture

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible.Examples

open V2Int64.Examples (limits batch)

/-- The actual root callback consumes [4, 17) in the advertised footer. -/
theorem root_read : Footer.Wire.readSchemaElement ⟨Footer.fileBytes source 52 174, {}, .canonical⟩ 4 =
    .ok (root, 17) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible.Fixture.root_read

/-- Entire unmodified Compact footer, retaining the explicit REQUIRED root. -/
theorem wire : Footer.Wire.Compatible.MetadataWire (fun _ => .int64)
    ⟨Footer.fileBytes source 52 174, {}, .canonical⟩ 0 122 metadata :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible.Fixture.fileWire

theorem parsed : Footer.readMetadataPrefix ⟨Footer.fileBytes source 52 174, {}, .canonical⟩ 0 =
    .ok (metadata, 122) := Footer.Wire.Compatible.readMetadataPrefix wire

/-- The original 182-byte writer file has independent group and layout evidence. -/
theorem original :
    (∃ f : File limits, f.bytes = source ∧ f.metadata = metadata ∧ f.LocalLayout) ∧
    Layout.check limits V2Int64.Examples.schema source = true ∧
    readAll limits V2Int64.Examples.schema source = .ok ⟨V2Int64.Examples.schema, ⟨[batch], .eos⟩⟩ :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible.Fixture.original

/-- The earlier strict 117-byte file embeds with the same observation. -/
theorem omitted :
    ∃ f : File limits, f.bytes = V2Int64.Examples.source ∧ f.metadata = V2Int64.Examples.metadata ∧
      f.LocalLayout ∧ readAll limits V2Int64.Examples.schema f.bytes =
        .ok ⟨V2Int64.Examples.schema, ⟨[batch], .eos⟩⟩ :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible.Fixture.omitted

/-- No alternative strict footer witness at these limits can admit the writer file. -/
theorem outside_strict (f : V2Int64.File limits) : f.bytes ≠ source :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible.Fixture.outside_strict f

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible.Examples
