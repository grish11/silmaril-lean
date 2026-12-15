module

public import Silmaril.Formats.Arrow.TimestampStream.Writer.Defs
import Silmaril.Proofs.Formats.Arrow.MetadataWriter.TimestampSchema

public section

namespace Silmaril.Formats.Arrow.MetadataWriter.TimestampSchema

open TimestampStream.Writer.Internal

theorem schemaMetadata_size (b : TimestampBatch.Binding) :
    (schemaMetadata b).len = schemaSize b :=
  Proofs.Formats.Arrow.MetadataWriter.TimestampSchema.schemaMetadata_size b

theorem schemaMetadata_wf (b : TimestampBatch.Binding) : (schemaMetadata b).wf = true :=
  Proofs.Formats.Arrow.MetadataWriter.TimestampSchema.schemaMetadata_wf b

/-- The full V5 metadata slice recovers the UTF-8 field name, nullability,
unit and optional UTC annotation under the serializer's own bounds. -/
theorem readSchema_timestamp {limits : Limits} {b : TimestampBatch.Binding}
    (supported : b.metadata.timezone = none ∨ b.metadata.timezone = some "UTC")
    (fields : 0 < limits.fields) (signed : schemaSize b < 2^31)
    (cap : schemaSize b ≤ limits.metadataBytes) :
    let bytes := schemaMetadata b
    SchemaReader.readMessage limits (bytes.slice 0 bytes.len) =
      .ok ⟨.little, [⟨b.name, b.nullable, .timestamp
        (match b.metadata.unit with
        | .second => .second
        | .millisecond => .millisecond
        | .microsecond => .microsecond
        | .nanosecond => .nanosecond) b.metadata.timezone⟩]⟩ :=
  Proofs.Formats.Arrow.MetadataWriter.TimestampSchema.readSchema_timestamp supported fields signed cap

end Silmaril.Formats.Arrow.MetadataWriter.TimestampSchema
