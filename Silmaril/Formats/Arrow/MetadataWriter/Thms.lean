module

public import Silmaril.Formats.Arrow.MetadataWriter.Defs
import Silmaril.Proofs.Formats.Arrow.MetadataWriter.Size

@[expose] public section

namespace Silmaril.Formats.Arrow.MetadataWriter

theorem Wire.schemaPayload_wf (fields : List Field) : (schemaPayload fields).wf = true :=
  Proofs.Formats.Arrow.MetadataWriter.schemaPayload_wf fields

theorem Wire.schemaPayload_size (fields : List Field) :
    (schemaPayload fields).len = schemaPayloadSize fields :=
  Proofs.Formats.Arrow.MetadataWriter.schemaPayload_size fields

theorem Wire.schemaPayload_aligned (fields : List Field) : schemaPayloadSize fields % 8 = 0 :=
  Proofs.Formats.Arrow.MetadataWriter.schemaPayload_aligned fields

theorem wireSize_aligned (message : Message) : 0 < wireSize message ∧ wireSize message % 8 = 0 :=
  Proofs.Formats.Arrow.MetadataWriter.wireSize_aligned message

/-- Serialization computes the exact padded extent within the signed
framing range and the configured metadata budget. -/
theorem serialize_extent {limits : Limits} {message : Message} {bytes : KBytes}
    (written : serialize limits message = .ok bytes) :
    bytes.wf = true ∧ bytes.len = wireSize message ∧ bytes.len < 2^31 ∧
      bytes.len ≤ limits.metadataBytes :=
  Proofs.Formats.Arrow.MetadataWriter.serialize_extent written

/-- A successful write recovers the original message from its whole metadata
window. This includes the body length and explicit row count. -/
theorem emit_exact {limits : Limits} {message : Message} {bytes : KBytes}
    (written : emit limits message = .ok bytes) :
    readMessage limits (bytes.slice 0 bytes.len) = .ok message ∧ bytes.wf = true ∧
      bytes.len = wireSize message ∧ 0 < bytes.len ∧ bytes.len < 2^31 ∧
      bytes.len % 8 = 0 ∧ bytes.len ≤ limits.metadataBytes :=
  Proofs.Formats.Arrow.MetadataWriter.emit_exact written

/-- If metadata serialization already returns exact bytes and the existing
metadata reader accepts that whole self-slice as the original message, then the
checked metadata writer gate returns those same bytes. This isolates the
remaining proof obligations to an exact serializer result and an exact reader
fact at the metadata boundary. -/
theorem emit_of_serialize_of_readback {limits : Limits} {message : Message} {bytes : KBytes}
    (serialized : serialize limits message = .ok bytes)
    (readback : readMessage limits (bytes.slice 0 bytes.len) = .ok message) :
    emit limits message = .ok bytes := by
  unfold emit
  rw [serialized]
  simp [Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [readback]
  simp

end Silmaril.Formats.Arrow.MetadataWriter
