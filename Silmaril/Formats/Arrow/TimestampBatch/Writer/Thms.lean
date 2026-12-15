module

public import Silmaril.Formats.Arrow.TimestampBatch.Writer.Defs
import Silmaril.Proofs.Formats.Arrow.TimestampBatch.Writer

public section

namespace Silmaril.Formats.Arrow.TimestampBatch.Writer

/-- Exact same-unit signed 64-bit encoding succeeds when every retained tick is
within the Int64 payload range. -/
theorem encodeBufferLE_of_tickBounds {binding : TimestampBatch.Binding}
    {values : List (TimestampBatch.Value binding)}
    (hvalues : ∀ value ∈ values,
      Int64.minValue.toInt ≤ value.ticks ∧ value.ticks ≤ Int64.maxValue.toInt) :
    ∃ encoded, binding.metadata.encodeBufferLE values = .ok encoded :=
  Proofs.Formats.Arrow.TimestampBatch.Writer.encodeBufferLE_of_tickBounds hvalues

/-- Under the same Int64 payload bounds, the nullable TIMESTAMP record parts are
exactly the validity bitmap and the little-endian signed payload bytes. -/
theorem encodeParts_of_tickBounds {binding : TimestampBatch.Binding}
    {slots : TimestampBatch.Column binding}
    (hvalues : ∀ value ∈ slots.map (·.getD ⟨0⟩),
      Int64.minValue.toInt ≤ value.ticks ∧ value.ticks ≤ Int64.maxValue.toInt) :
    ∃ encoded,
      binding.metadata.encodeBufferLE (slots.map (·.getD ⟨0⟩)) = .ok encoded ∧
      encodeParts binding slots =
        .ok [Arrow.Writer.emitBitmap slots,
          Arrow.Writer.emitWords 1 (encoded.data.toList.map UInt8.toNat)] :=
  Proofs.Formats.Arrow.TimestampBatch.Writer.encodeParts_of_tickBounds hvalues

/-- Once the caller has exact signed payload bytes for the retained TIMESTAMP
values and the existing metadata writer admits the derived one-column
RecordBatch message, the record emitter returns the standard Arrow IPC frame
for those exact bytes. This isolates the remaining writer-side blocker to the
metadata/message layer rather than the timestamp value packing itself. -/
theorem emitRecord_of_encodedValues {limits : Arrow.Limits} {binding : TimestampBatch.Binding}
    {slots : TimestampBatch.Column binding} {encoded : Formats.Bytes} {metadata : KBytes}
    (hbatches : 0 < limits.batches)
    (hrows : slots.length ≤ limits.rows)
    (hnullable : binding.nullable = true ∨ slots.any Option.isNone = false)
    (hencode : binding.metadata.encodeBufferLE (slots.map (·.getD ⟨0⟩)) = .ok encoded)
    (hpayloadBytes :
      (Arrow.Writer.emitWords 1 (encoded.data.toList.map UInt8.toNat)).len = 8 * slots.length)
    (hbody : (slots.length + 7) / 8 + Arrow.Writer.padding ((slots.length + 7) / 8) +
        8 * slots.length ≤ limits.bodyBytes)
    (hmetadata :
      let payload := Arrow.Writer.emitWords 1 (encoded.data.toList.map UInt8.toNat)
      let (_buffers, body) := Arrow.Writer.packBuffers 0 [Arrow.Writer.emitBitmap slots, payload]
      let node : FieldNode := ⟨slots.length, slots.countP Option.isNone⟩
      let message : Message := ⟨.recordBatch ⟨slots.length, [node], _buffers⟩, body.len⟩
      Formats.Arrow.MetadataWriter.emit limits message = .ok metadata) :
    let payload := Arrow.Writer.emitWords 1 (encoded.data.toList.map UInt8.toNat)
    let (_buffers, body) := Arrow.Writer.packBuffers 0 [Arrow.Writer.emitBitmap slots, payload]
    emitRecord limits binding slots =
      .ok (StreamWriter.envelopeBytes metadata.len ++ (metadata ++ body)) :=
  Proofs.Formats.Arrow.TimestampBatch.Writer.emitRecord_of_encodedValues
    hbatches hrows hnullable hencode hpayloadBytes hbody hmetadata

end Silmaril.Formats.Arrow.TimestampBatch.Writer
