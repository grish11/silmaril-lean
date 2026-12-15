module

public import Silmaril.Formats.Arrow.MetadataWriter.FixedSizeBinarySchema.Defs
public import Silmaril.Formats.Arrow.StreamWriter.Window.Defs
import Silmaril.Proofs.Formats.Arrow.MetadataWriter.FixedSizeBinarySchema.Schema

public section

namespace Silmaril.Formats.Arrow.MetadataWriter.FixedSizeBinarySchema

/-- The padded V5 metadata has its precomputed positive, aligned extent. -/
theorem metadata_extent (fs : List Declaration) :
    (metadata fs).wf = true ∧ (metadata fs).len = schemaSize fs ∧
      0 < schemaSize fs ∧ schemaSize fs % 8 = 0 :=
  Proofs.Formats.Arrow.MetadataWriter.FixedSizeBinarySchema.metadata_extent fs

/-- Read actual FixedSizeBinary fields from the original metadata slice. -/
theorem read_metadata {l : Limits} {fs : List Declaration} (h : SchemaBounds l fs) :
    readMetadata l ((metadata fs).slice 0 (schemaSize fs)) = .ok fs :=
  Proofs.Formats.Arrow.MetadataWriter.FixedSizeBinarySchema.read_metadata h

theorem header_wf (fs : List Declaration) : (header fs).wf = true :=
  Proofs.Formats.Arrow.MetadataWriter.FixedSizeBinarySchema.header_wf fs

/-- Reading the first frame preserves names, nullability and widths in order, even with a suffix. -/
theorem read_schema_at {l : Limits} {fs : List Declaration} (h : SchemaBounds l fs)
    {input : KBytes} (valid : input.wf = true) (w : StreamWriter.Window (header fs) input 0) :
    readSchema l input = .ok (fs, 8 + schemaSize fs) :=
  Proofs.Formats.Arrow.MetadataWriter.FixedSizeBinarySchema.read_schema_at h valid w

/-- Width, field and byte bounds suffice for checked emission, including metadata readback. -/
theorem emit_schema {l : Limits} {fs : List Declaration} (h : SchemaBounds l fs) :
    emitSchema l fs = .ok (header fs) :=
  Proofs.Formats.Arrow.MetadataWriter.FixedSizeBinarySchema.emit_schema h

/-- Bind the original FixedSizeBinary declarations before any record is read. -/
theorem bind_schema {l : Limits} {fs : List Declaration} (h : SchemaBounds l fs)
    {input : KBytes} (valid : input.wf = true) (w : StreamWriter.Window (header fs) input 0) :
    ∃ b, bindSchema l input = .ok b ∧ b.fields = fs ∧ b.next = 8 + schemaSize fs :=
  Proofs.Formats.Arrow.MetadataWriter.FixedSizeBinarySchema.bind_schema h valid w

/-- Exactly the finite width and schema bounds admit checked emission. -/
theorem emit_schema_iff {l : Limits} {fs : List Declaration} {bytes : KBytes} :
    emitSchema l fs = .ok bytes ↔ SchemaBounds l fs ∧ bytes = header fs :=
  Proofs.Formats.Arrow.MetadataWriter.FixedSizeBinarySchema.emit_schema_iff

end Silmaril.Formats.Arrow.MetadataWriter.FixedSizeBinarySchema
