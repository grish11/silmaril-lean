module

public import Silmaril.Formats.Arrow.RecursiveSchema.Writer.Defs
public import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Defs
import Silmaril.Proofs.Formats.Arrow.MetadataWriter.BinarySchema

namespace Silmaril.Formats.Arrow.MetadataWriter

open RecursiveSchema.Binary (Kind)
open RecursiveSchema.Writer.Wire (metadataSize metadataWith)

/-- The recursive V5 reader recovers every named, childless INT32 or
Binary declaration on the padded metadata slice, including repeated names. -/
public theorem readSchema_binary (limits : RecursiveSchema.Limits) (schema : RecursiveSchema.Binary.Schema)
    (shapes : ∀ f ∈ schema.fields, ∃ (name : String) (nullable : Bool),
      f = .node name nullable (.wire .int32) [] ∨ f = .node name nullable .binary [])
    (width : schema.fields.length ≤ limits.ipc.fields) (deep : schema.fields ≠ [] → 0 < limits.depth)
    (signed : metadataSize schema < 2^31) (cap : metadataSize schema ≤ limits.ipc.metadataBytes) :
    let bytes := metadataWith id schema
    bytes.wf = true ∧ bytes.len = metadataSize schema ∧ 0 < bytes.len ∧ bytes.len % 8 = 0 ∧
      RecursiveSchema.readMessageFor Kind limits (bytes.slice 0 bytes.len) = .ok schema :=
  Proofs.Formats.Arrow.MetadataWriter.BinarySchema.readSchema_binary limits schema shapes width deep signed cap

/-- The signed 64-bit Int table, UTF-8 name and nullability are recovered
at each position of the recursive V5 writer's flat schema. -/
public theorem readSchema_int64 (limits : RecursiveSchema.Limits) (schema : RecursiveSchema.Binary.Schema)
    (shapes : ∀ f ∈ schema.fields, ∃ (name : String) (nullable : Bool),
      f = .node name nullable (.wire .int64) [])
    (width : schema.fields.length ≤ limits.ipc.fields) (deep : schema.fields ≠ [] → 0 < limits.depth)
    (signed : metadataSize schema < 2^31) (cap : metadataSize schema ≤ limits.ipc.metadataBytes) :
    let bytes := metadataWith id schema
    bytes.wf = true ∧ bytes.len = metadataSize schema ∧ 0 < bytes.len ∧ bytes.len % 8 = 0 ∧
      RecursiveSchema.readMessageFor Kind limits (bytes.slice 0 bytes.len) = .ok schema :=
  Proofs.Formats.Arrow.MetadataWriter.BinarySchema.readSchema_int64 limits schema shapes width deep signed cap

end Silmaril.Formats.Arrow.MetadataWriter
