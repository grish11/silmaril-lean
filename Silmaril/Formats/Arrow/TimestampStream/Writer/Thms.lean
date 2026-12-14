module

public import Silmaril.Formats.Arrow.TimestampStream.Writer.Defs
import Silmaril.Proofs.Formats.Arrow.TimestampStream.Writer.RoundTrip

public section

namespace Silmaril.Formats.Arrow.TimestampStream.Writer

/-- The direct Schema serializer succeeds exactly on the supported timezone
profile and configured metadata/field budgets, returning the standard envelope
followed by the custom one-field TIMESTAMP schema metadata. -/
theorem serializeSchema_of_supported {limits : Limits} {binding : TimestampBatch.Binding}
    (htz : binding.metadata.timezone = none ∨ binding.metadata.timezone = some "UTC")
    (hfields : 0 < limits.fields)
    (hsize : Internal.schemaSize binding < 2^31)
    (hbudget : Internal.schemaSize binding ≤ limits.metadataBytes) :
    Internal.serializeSchema limits binding =
      .ok (StreamWriter.envelopeBytes (Internal.schemaSize binding) ++ Internal.schemaMetadata binding) :=
  Proofs.Formats.Arrow.TimestampStream.Writer.serializeSchema_of_supported htz hfields hsize hbudget

/-- The preflight size equals the actual padded Schema metadata extent. -/
theorem schemaMetadata_size (binding : TimestampBatch.Binding) :
    (Internal.schemaMetadata binding).len = Internal.schemaSize binding :=
  Proofs.Formats.Arrow.TimestampStream.Writer.schemaMetadata_size binding

/-- The Schema frame reads back to the exact descriptor and consumes the full frame. -/
theorem readSchema_of_reader {limits : Limits} {binding : TimestampBatch.Binding}
    (hsize : Internal.schemaSize binding < 2^31)
    (hbudget : Internal.schemaSize binding ≤ limits.metadataBytes)
    (hread : SchemaReader.readMessage limits
      ((StreamWriter.envelopeBytes (Internal.schemaSize binding) ++ Internal.schemaMetadata binding).slice 8
        (Internal.schemaSize binding)) =
        .ok ⟨.little,
          [⟨binding.name, binding.nullable,
            .timestamp
              (match binding.metadata.unit with
              | .second => .second
              | .millisecond => .millisecond
              | .microsecond => .microsecond
              | .nanosecond => .nanosecond)
              binding.metadata.timezone⟩]⟩) :
    TimestampStream.readSchema limits
      (StreamWriter.envelopeBytes (Internal.schemaSize binding) ++ Internal.schemaMetadata binding) =
      .ok ⟨binding,
        (StreamWriter.envelopeBytes (Internal.schemaSize binding) ++ Internal.schemaMetadata binding).len⟩ :=
  Proofs.Formats.Arrow.TimestampStream.Writer.readSchema_of_reader hsize hbudget hread

/-- Supported direct Schema serialization plus an independently checked
canonical Schema-reader result suffices for the existing `emitSchema` gate.
This theorem does not assume `emitSchema` success and leaves the concrete
schema-reader admission as a separate reusable obligation. -/
theorem emitSchema_of_supported_of_reader {limits : Limits} {binding : TimestampBatch.Binding}
    (htz : binding.metadata.timezone = none ∨ binding.metadata.timezone = some "UTC")
    (hfields : 0 < limits.fields)
    (hsize : Internal.schemaSize binding < 2^31)
    (hbudget : Internal.schemaSize binding ≤ limits.metadataBytes)
    (hread : SchemaReader.readMessage limits
      ((StreamWriter.envelopeBytes (Internal.schemaSize binding) ++ Internal.schemaMetadata binding).slice 8
        (Internal.schemaSize binding)) =
        .ok ⟨.little,
          [⟨binding.name, binding.nullable,
            .timestamp
              (match binding.metadata.unit with
              | .second => .second
              | .millisecond => .millisecond
              | .microsecond => .microsecond
              | .nanosecond => .nanosecond)
              binding.metadata.timezone⟩]⟩) :
    emitSchema limits binding =
      .ok (StreamWriter.envelopeBytes (Internal.schemaSize binding) ++ Internal.schemaMetadata binding) :=
  Proofs.Formats.Arrow.TimestampStream.Writer.emitSchema_of_supported_of_reader
    htz hfields hsize hbudget hread

/-- The Schema frame reads back to the exact descriptor and consumes the full frame. -/
theorem emitSchema_readback {limits : Limits} {binding : TimestampBatch.Binding} {frame : KBytes}
    (written : emitSchema limits binding = .ok frame) :
    TimestampStream.readSchema limits frame = .ok (binding, frame.len) :=
  Proofs.Formats.Arrow.TimestampStream.Writer.emitSchema_readback written

/-- The stream is the certified native Schema and the records in input order,
terminated by the existing exact EOS marker. -/
theorem emit_wire {limits : ObservationLimits} {binding : TimestampBatch.Binding}
    {batches : List (TimestampBatch.Column binding)} {wire : KBytes}
    (written : emit limits binding batches = .ok wire) :
    ∃ schema records, emitSchema limits.ipc binding = .ok schema ∧
      (batches.zipIdx.mapM fun (slots, index) => Internal.emitRecord limits.ipc binding slots index) = .ok records ∧
      wire = schema ++ records.foldr (· ++ ·) StreamWriter.eos :=
  Proofs.Formats.Arrow.TimestampStream.Writer.emit_wire written

/-- The checked reader recovers the exact descriptor and ordered nullable
signed ticks with the input batch boundaries. -/
theorem emit_readback {limits : ObservationLimits} {binding : TimestampBatch.Binding}
    {batches : List (TimestampBatch.Column binding)} {wire : KBytes}
    (written : emit limits binding batches = .ok wire) :
    ∃ result, TimestampStream.read limits.ipc wire = .ok result ∧ result.binding = binding ∧
      result.batches.map TimestampBatch.Writer.tickCounts = batches.map TimestampBatch.Writer.tickCounts :=
  Proofs.Formats.Arrow.TimestampStream.Writer.emit_readback written

/-- If unchecked stream serialization already returns exact bytes and the
existing timestamp stream reader accepts those same bytes as the original
binding and ordered batches, then the checked writer gate returns those bytes.
This isolates the remaining proof obligations to an exact serializer result and
an exact whole-stream readback at the existing checked writer boundary. -/
theorem emit_of_serialize_of_readback {limits : ObservationLimits}
    {binding : TimestampBatch.Binding}
    {batches : List (TimestampBatch.Column binding)} {wire : KBytes}
    (serialized : Internal.serialize limits binding batches = .ok wire)
    (readback : TimestampStream.read limits.ipc wire = .ok ⟨binding, batches⟩) :
    emit limits binding batches = .ok wire := by
  unfold emit
  rw [serialized]
  simp [Bind.bind, Except.bind, Except.mapError]
  rw [readback]
  simp [descriptor, Pure.pure, Except.pure]

/-- Successful emission is an exact readback of the same binding and ordered
nullable slots. In particular, the unit, timezone, signed ticks, nulls, and
batch boundaries are preserved by the existing writer/reader pair. -/
theorem emit_roundtrip {limits : ObservationLimits} {binding : TimestampBatch.Binding}
    {batches : List (TimestampBatch.Column binding)} {wire : KBytes}
    (written : emit limits binding batches = .ok wire) :
    TimestampStream.read limits.ipc wire = .ok ⟨binding, batches⟩ :=
  Proofs.Formats.Arrow.TimestampStream.Writer.emit_roundtrip written

end Silmaril.Formats.Arrow.TimestampStream.Writer
