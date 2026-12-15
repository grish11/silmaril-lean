module

public import Silmaril.Formats.Arrow.MetadataWriter.Defs
import Silmaril.Proofs.Formats.Arrow.MetadataWriter.Int32Schema

public section

namespace Silmaril.Formats.Arrow.MetadataWriter

open Wire (schemaBytes schemaPayloadSize)

/-- The normalized schema reader recovers every emitted V5 INT32 field in
order, including its UTF-8 name and nullability, from the full metadata slice.
Names need not be distinct or nonempty. -/
theorem readSchema_int32 {limits : Limits} (fs : List Field) (kinds : ∀ f ∈ fs, f.type = .int32)
    (width : fs.length ≤ limits.fields) (signed : 48 + schemaPayloadSize fs < 2^31)
    (cap : 48 + schemaPayloadSize fs ≤ limits.metadataBytes) :
    let bytes := schemaBytes fs 0
    SchemaReader.readMessage limits (bytes.slice 0 bytes.len) =
      .ok ⟨.little, fs.map fun f => ⟨f.name, f.nullable, .primitive .int32⟩⟩ :=
  Proofs.Formats.Arrow.MetadataWriter.Int32Schema.readSchema_int32 fs kinds width signed cap

end Silmaril.Formats.Arrow.MetadataWriter
