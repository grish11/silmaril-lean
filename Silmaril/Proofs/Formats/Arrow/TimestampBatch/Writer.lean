module

public import Silmaril.Formats.Arrow.TimestampBatch.Writer.Defs
import Silmaril.Formats.Arrow.StreamWriter.Thms
import Silmaril.Formats.Arrow.Writer.Thms
import Silmaril.Numeric.Timestamp.Thms
import Init.Omega

public section

namespace Silmaril.Proofs.Formats.Arrow.TimestampBatch.Writer

open Silmaril.Formats
open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.TimestampBatch
open Silmaril.Formats.Arrow.TimestampBatch.Writer
open Silmaril.Numeric.Timestamp
open Silmaril.Numeric.Timestamp.Ticks

private theorem sameUnit_toInt64_ok {kind : Kind} {unit : TickUnit}
    (value : Ticks kind unit)
    (hlo : Int64.minValue.toInt ≤ value.ticks)
    (hhi : value.ticks ≤ Int64.maxValue.toInt) :
    value.toInt64 unit = .ok (Int64.ofIntLE value.ticks hlo hhi) := by
  apply Ticks.toInt64_eq_ok_iff.mpr
  cases value
  simp [Ticks.denote, Ticks.ofInt64, Int64.toInt_ofIntLE]

private theorem mapM_toInt64_of_tickBounds {kind : Kind} {unit : TickUnit}
    {values : List (Ticks kind unit)}
    (hvalues : ∀ value ∈ values,
      Int64.minValue.toInt ≤ value.ticks ∧ value.ticks ≤ Int64.maxValue.toInt) :
    ∃ encoded, (values.mapM fun value => value.toInt64 unit) = .ok encoded := by
  induction values with
  | nil => exact ⟨[], rfl⟩
  | cons head tail ih =>
      have hhead : Int64.minValue.toInt ≤ head.ticks ∧ head.ticks ≤ Int64.maxValue.toInt :=
        hvalues head (by simp)
      have htail : ∀ value ∈ tail,
          Int64.minValue.toInt ≤ value.ticks ∧ value.ticks ≤ Int64.maxValue.toInt := by
        intro value member
        exact hvalues value (by simp [member])
      obtain ⟨tailEncoded, htailOk⟩ := ih htail
      let payload : Int64 := Int64.ofIntLE head.ticks hhead.1 hhead.2
      have hheadOk : head.toInt64 unit = .ok payload := sameUnit_toInt64_ok head hhead.1 hhead.2
      refine ⟨payload :: tailEncoded, ?_⟩
      simp [Bind.bind, Except.bind, Pure.pure, Except.pure, hheadOk, htailOk]

private theorem sum_const_eight {α : Type} (values : List α) :
    (values.map fun _ => 8).sum = 8 * values.length := by
  induction values with
  | nil => rfl
  | cons _ values ih =>
      simp [ih]
      omega

private theorem encodeInt64_length (values : List Int64) :
    (Formats.Parquet.Plain.encodeInt64 values).length = 8 * values.length := by
  rw [Formats.Parquet.Plain.encodeInt64, Formats.Parquet.Plain.encodeWords, Formats.Bytes.length_ofList]
  induction values with
  | nil => rfl
  | cons value rest ih =>
      simp [Formats.Parquet.Plain.writeUInt64Word, KBytes.unpack, sum_const_eight]
      omega

private theorem padding_mul_eight (count : Nat) : Arrow.Writer.padding (8 * count) = 0 := by
  unfold Arrow.Writer.padding
  omega

theorem encodeBufferLE_of_tickBounds {binding : TimestampBatch.Binding}
    {values : List (TimestampBatch.Value binding)}
    (hvalues : ∀ value ∈ values,
      Int64.minValue.toInt ≤ value.ticks ∧ value.ticks ≤ Int64.maxValue.toInt) :
    ∃ encoded, binding.metadata.encodeBufferLE values = .ok encoded := by
  unfold ColumnarTimestamp.Arrow.Metadata.encodeBufferLE ColumnarTimestamp.Wire.encodeLE
  obtain ⟨payloads, hpayloads⟩ := mapM_toInt64_of_tickBounds hvalues
  refine ⟨Formats.Parquet.Plain.encodeInt64 payloads, ?_⟩
  simp [hpayloads, Except.map]

theorem encodeParts_of_tickBounds {binding : TimestampBatch.Binding}
    {slots : TimestampBatch.Column binding}
    (hvalues : ∀ value ∈ slots.map (·.getD ⟨0⟩),
      Int64.minValue.toInt ≤ value.ticks ∧ value.ticks ≤ Int64.maxValue.toInt) :
    ∃ encoded,
      binding.metadata.encodeBufferLE (slots.map (·.getD ⟨0⟩)) = .ok encoded ∧
      encodeParts binding slots =
        .ok [Arrow.Writer.emitBitmap slots,
          Arrow.Writer.emitWords 1 (encoded.data.toList.map UInt8.toNat)] := by
  obtain ⟨encoded, hencode⟩ := encodeBufferLE_of_tickBounds hvalues
  refine ⟨encoded, hencode, ?_⟩
  unfold encodeParts
  rw [hencode]
  rfl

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
      .ok (StreamWriter.envelopeBytes metadata.len ++ (metadata ++ body)) := by
  let payload := Arrow.Writer.emitWords 1 (encoded.data.toList.map UInt8.toNat)
  let pieces := [Arrow.Writer.emitBitmap slots, payload]
  let packed := Arrow.Writer.packBuffers 0 pieces
  let node : FieldNode := ⟨slots.length, slots.countP Option.isNone⟩
  let message : Message := ⟨.recordBatch ⟨slots.length, [node], packed.1⟩, packed.2.len⟩
  have hpayloadBytes' : payload.len = 8 * slots.length := by
    simpa [payload] using hpayloadBytes
  have hbodyLen : packed.2.len =
      (slots.length + 7) / 8 + Arrow.Writer.padding ((slots.length + 7) / 8) + 8 * slots.length := by
    unfold packed pieces
    rw [Arrow.Writer.packBuffers_length]
    simp [Arrow.Writer.emitBitmap_length, hpayloadBytes', padding_mul_eight]
  have hbodyWf : packed.2.wf = true := by
    apply Arrow.Writer.packBuffers_wf 0 pieces
    intro piece member
    unfold pieces at member
    simp at member
    rcases member with rfl | rfl
    · unfold Arrow.Writer.emitBitmap
      exact Arrow.Writer.emitWords_wf _ _
    · unfold payload
      exact Arrow.Writer.emitWords_wf _ _
  have hbodyChecked : StreamWriter.checkBody limits message packed.2 = .ok () := by
    unfold StreamWriter.checkBody message
    simp [packed, hbodyWf, Arrow.Writer.packBuffers_aligned 0 pieces]
    exact hbodyLen ▸ hbody
  have hframe : StreamWriter.emitFrame limits message packed.2 =
      .ok (StreamWriter.envelopeBytes metadata.len ++ (metadata ++ packed.2)) := by
    exact StreamWriter.emitFrame_of_metadata hbodyChecked hmetadata
  unfold emitRecord
  have hbatchNe : limits.batches ≠ 0 := Nat.ne_of_gt hbatches
  have hrows' : ¬ limits.rows < slots.length := Nat.not_lt.mpr hrows
  have hnulls : ¬ (!binding.nullable && slots.any Option.isNone) := by
    cases hnullable with
    | inl h => simp [h]
    | inr h => simp [h]
  rw [ite_eq_right hbatchNe, ite_eq_right hrows', ite_eq_right hnulls]
  rw [ite_eq_right (Nat.not_lt_of_ge hbody)]
  unfold encodeParts
  rw [hencode]
  change Except.mapError Error.writer
      (StreamWriter.emitFrame limits
        { header := MessageHeader.recordBatch
            { rowCount := slots.length
              nodes := [{ length := slots.length, nullCount := slots.countP Option.isNone }]
              buffers := (Arrow.Writer.packBuffers 0
                [Arrow.Writer.emitBitmap slots,
                  Arrow.Writer.emitWords 1 (encoded.data.toList.map UInt8.toNat)]).1 }
          bodyLength := (Arrow.Writer.packBuffers 0
            [Arrow.Writer.emitBitmap slots,
              Arrow.Writer.emitWords 1 (encoded.data.toList.map UInt8.toNat)]).2.len }
        ((Arrow.Writer.packBuffers 0
          [Arrow.Writer.emitBitmap slots,
            Arrow.Writer.emitWords 1 (encoded.data.toList.map UInt8.toNat)]).2)) =
      .ok (StreamWriter.envelopeBytes metadata.len ++
        (metadata ++ (Arrow.Writer.packBuffers 0
          [Arrow.Writer.emitBitmap slots,
            Arrow.Writer.emitWords 1 (encoded.data.toList.map UInt8.toNat)]).2))
  simpa [Except.mapError] using congrArg (Except.mapError Error.writer) hframe

end Silmaril.Proofs.Formats.Arrow.TimestampBatch.Writer
