module

public import Silmaril.Formats.Arrow.TimestampStream.Writer.Defs
import Silmaril.Proofs.Formats.Arrow.TimestampStream.Writer.RoundTrip
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Formats.Arrow.MetadataWriter.Thms
import Silmaril.Formats.Arrow.StreamWriter.Thms
import Silmaril.Formats.Arrow.StreamWriter.Window.Thms
import Silmaril.Formats.Arrow.TimestampBatch.Thms
import Silmaril.Formats.Arrow.TimestampBatch.Writer.Thms
import Silmaril.Formats.Arrow.TimestampStream.Thms
import Silmaril.Formats.Arrow.Writer.Thms
import Silmaril.Formats.Parquet.Plain.Thms
import Silmaril.Numeric.Timestamp.Thms
import Silmaril.Prelude.Bytes.Equiv.Thms

/-! The fixed three-row shape determines the record metadata independently of
the payloads. Recover the bitmap and signed words from the packed body, then
transport that decode to the body slice in the framed stream. -/

public section

namespace Silmaril.Proofs.Formats.Arrow.TimestampStream.Writer

open Silmaril.Formats Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.TimestampStream.Writer
open Silmaril.Numeric.Timestamp (Ticks)

private def slots (b : TimestampBatch.Binding) (x y : Int64) : TimestampBatch.Column b :=
  [some (b.metadata.decode x), none, some (b.metadata.decode y)]

private def values (x y : Int64) := Parquet.Plain.encodeInt64 [x, 0, y]

private def payload (x y : Int64) :=
  Arrow.Writer.emitWords 1 ((values x y).data.toList.map UInt8.toNat)

private def batch : RecordBatch := ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩
private def message : Message := ⟨.recordBatch batch, 32⟩
private def metadata := MetadataWriter.Wire.batchBytes batch 32

private theorem metadata_emit : MetadataWriter.emit {} message = .ok metadata :=
  MetadataWriter.emit_of_serialize_of_readback (by rfl)
    readMessage_flatWriterThreeRowOneNullInt64Record_fullSlice

private theorem encode (b : TimestampBatch.Binding) (x y : Int64) :
    b.metadata.encodeBufferLE ((slots b x y).map (·.getD ⟨0⟩)) = .ok (values x y) := by
  have zero : (⟨0⟩ : TimestampBatch.Value b) = b.metadata.decode 0 := rfl
  simp [slots, values, ColumnarTimestamp.Arrow.Metadata.encodeBufferLE,
    ColumnarTimestamp.Wire.encodeLE, zero, ColumnarTimestamp.Arrow.Metadata.decode,
    Ticks.toInt64_ofInt64, Except.map, Bind.bind, Except.bind, Pure.pure, Except.pure]

-- The writer traverses the ByteArray, while the decoder observes its data array.
private theorem bytes_list (a : ByteArray) : a.toList = a.data.toList := by
  have loop (i : Nat) (r : List UInt8) :
      ByteArray.toList.loop a i r = r.reverse ++ a.data.toList.drop i := by
    fun_induction ByteArray.toList.loop a i r with
    | case1 i r h ih =>
      have hi : i < a.data.toList.length := by simpa using h
      rw [ih, List.drop_eq_getElem_cons hi]
      simp [ByteArray.get!, getElem!_pos, h]
    | case2 i r h =>
      have hi : a.data.toList.length ≤ i := by simpa using Nat.le_of_not_lt h
      simp [List.drop_eq_nil_of_le hi]
  simpa [ByteArray.toList] using loop 0 []

private theorem payload_len (x y : Int64) : (payload x y).len = 24 := by
  rw [payload, Arrow.Writer.emitWords_length, Nat.one_mul, List.length_map, bytes_list]
  change (values x y).toList.length = 24
  rw [Bytes.length_toList, values, Parquet.Plain.encodeInt64, Parquet.Plain.encodeWords,
    Bytes.length_ofList]
  simp [Parquet.Plain.writeUInt64Word, KBytes.unpack]

private def pieces (b : TimestampBatch.Binding) (x y : Int64) :=
  [Arrow.Writer.emitBitmap (slots b x y), payload x y]

private def packed (b : TimestampBatch.Binding) (x y : Int64) :=
  Arrow.Writer.packBuffers 0 (pieces b x y)

private theorem pieces_wf (b : TimestampBatch.Binding) (x y : Int64) :
    ∀ piece ∈ pieces b x y, piece.wf = true := by
  simp [pieces, Arrow.Writer.emitBitmap, payload, Arrow.Writer.emitWords_wf]

private theorem body_len (b : TimestampBatch.Binding) (x y : Int64) :
    (packed b x y).2.len = 32 := by
  rw [packed, Arrow.Writer.packBuffers_length]
  simp [pieces, Arrow.Writer.emitBitmap_length, slots, payload_len, Arrow.Writer.padding]

private theorem buffers (b : TimestampBatch.Binding) (x y : Int64) :
    (packed b x y).1 = batch.buffers := by
  simp [packed, pieces, Arrow.Writer.packBuffers, Arrow.Writer.emitBitmap_length, slots,
    payload_len, Arrow.Writer.padding, batch]

private theorem body_slices (b : TimestampBatch.Binding) (x y : Int64) :
    let body := (packed b x y).2
    body.slice 0 1 ≈ Arrow.Writer.emitBitmap (slots b x y) ∧
      (body.slice 8 24).toByteArray = (values x y).data := by
  let body := (packed b x y).2
  have wf : body.wf = true := Arrow.Writer.packBuffers_wf 0 _ (pieces_wf b x y)
  have len : body.len = 32 := body_len b x y
  have h : Arrow.Writer.PackedWire body.toList 0 (pieces b x y) (packed b x y).1 :=
    Arrow.Writer.packBuffers_exact _ (pieces_wf b x y)
  rw [buffers] at h
  simp only [Arrow.Writer.PackedWire, pieces, batch, Arrow.Writer.emitBitmap_length,
    payload_len, slots, List.length_cons, List.length_nil] at h
  obtain ⟨_, bitmap, _, data, _⟩ := h
  constructor
  · change (body.slice 0 1).toList = _
    rw [KBytes.toList_slice _ _ _ wf (by omega)]
    exact bitmap
  · apply ByteArray.ext
    apply Array.toList_inj.mp
    change (body.slice 8 24).toList = _
    rw [KBytes.toList_slice _ _ _ wf (by omega)]
    change (body.toList.drop 8).take 24 = (payload x y).toList at data
    rw [data, payload, Arrow.Writer.emitBytes_bytes, bytes_list]

private theorem decode_body (b : TimestampBatch.Binding) (x y : Int64)
    (nullable : b.nullable = true) :
    TimestampBatch.decodeBatch {} b message (packed b x y).2 = .ok (slots b x y) := by
  let body := (packed b x y).2
  let bitmap := body.slice 0 1
  let validity := Arrow.Writer.emitBitmap (slots b x y)
  have wf : body.wf = true := Arrow.Writer.packBuffers_wf 0 _ (pieces_wf b x y)
  have len : body.len = 32 := body_len b x y
  have wfBitmap : bitmap.wf = true := KBytes.wf_slice body 0 1 wf (by omega)
  have wfValid : validity.wf = true := Arrow.Writer.emitWords_wf _ _
  obtain ⟨bits, words⟩ := body_slices b x y
  have same : bitmap.len = validity.len := KBytes.len_eq_of_equiv wfBitmap wfValid bits
  have size : bitmap.len = 1 := by simp [same, validity, Arrow.Writer.emitBitmap_length, slots]
  have bit (i : Nat) (bound : i < (slots b x y).length) :
      Body.validAt bitmap i = some (slots b x y)[i].isSome := by
    rw [← Arrow.Writer.emitBitmap_valid _ i bound]
    unfold Body.validAt
    rw [same, KBytes.get?_congr wfBitmap wfValid bits]
  have view : TimestampBatch.batchView {} b message body =
      .ok ⟨⟨3, 1⟩, bitmap, values x y⟩ := by
    change (body.slice 8 24).toByteArray = _ at words
    simp [TimestampBatch.batchView, message, batch, wf, len, nullable, Body.sliceBuffer,
      Body.BitmapExtent, bitmap, words, size]
    decide
  have decoded : b.metadata.decodeBufferLE 3 (values x y) =
      .ok [b.metadata.decode x, b.metadata.decode 0, b.metadata.decode y] := by
    have h := Parquet.Plain.decodeInt64_encodeInt64 [x, 0, y]
    change Parquet.Plain.decodeInt64 3 (values x y) = _ at h
    unfold ColumnarTimestamp.Arrow.Metadata.decodeBufferLE ColumnarTimestamp.Wire.decodeLE
    rw [h]
    rfl
  have bit0 : Body.validAt bitmap 0 = some true := bit 0 (by simp [slots])
  have bit1 : Body.validAt bitmap 1 = some false := bit 1 (by simp [slots])
  have bit2 : Body.validAt bitmap 2 = some true := bit 2 (by simp [slots])
  change TimestampBatch.decodeBatch {} b message body = _
  simp [TimestampBatch.decodeBatch, view, decoded, TimestampBatch.place, bit0, bit1, bit2,
    Bind.bind, Except.bind, Pure.pure, Except.pure, Except.mapError, slots]

private def frame (b : TimestampBatch.Binding) (x y : Int64) :=
  StreamWriter.envelopeBytes metadata.len ++ (metadata ++ (packed b x y).2)

private theorem record_emit (b : TimestampBatch.Binding) (x y : Int64)
    (nullable : b.nullable = true) :
    TimestampBatch.Writer.emitRecord {} b (slots b x y) = .ok (frame b x y) := by
  have rows : (slots b x y).length = 3 := rfl
  have nulls : (slots b x y).countP Option.isNone = 1 := rfl
  apply TimestampBatch.Writer.emitRecord_of_encodedValues
    (encoded := values x y) (metadata := metadata)
    (by decide) (by simp [rows]) (.inl nullable) (encode b x y)
    (by change (payload x y).len = _; rw [rows, payload_len])
    (by simp [rows, Arrow.Writer.padding])
  change MetadataWriter.emit {} ⟨.recordBatch ⟨_, [⟨_, _⟩], (packed b x y).1⟩,
    (packed b x y).2.len⟩ = .ok metadata
  rw [buffers, body_len, rows, nulls]
  exact metadata_emit

private theorem record_at (b : TimestampBatch.Binding) (x y : Int64)
    (nullable : b.nullable = true) {wire : KBytes} {start : Nat}
    (w : StreamWriter.Window (frame b x y) wire start) (aligned : start % 8 = 0) :
    (frame b x y).wf = true ∧ (frame b x y).len = 192 ∧
      readEnvelope {} wire start = .ok (.metadata 152) ∧
      TimestampStream.readBatch {} wire b start 152 = .ok (slots b x y, start + 192) := by
  let body := (packed b x y).2
  have wf : body.wf = true := Arrow.Writer.packBuffers_wf 0 _ (pieces_wf b x y)
  have len : body.len = 32 := body_len b x y
  have checked : StreamWriter.checkBody {} message body = .ok () := by
    simp [StreamWriter.checkBody, message, len, wf]
  have framed : StreamWriter.emitFrame {} message body = .ok (frame b x y) :=
    StreamWriter.emitFrame_of_metadata checked metadata_emit
  obtain ⟨fwf, flen, env, msg, raw, read, same⟩ := StreamWriter.emitFrame_exact framed
  change (frame b x y).len = 192 at flen
  change readBody {} (frame b x y) 160 32 = .ok raw at read
  have rawWf : raw.wf = true := by
    obtain ⟨_, _, _, bound, eq⟩ := (readBody_iff ..).1 read
    rw [eq]
    exact KBytes.wf_slice _ _ _ fwf bound
  refine ⟨fwf, flen, w.readEnvelope_at aligned fwf env, (TimestampStream.readBatch_iff ..).2 ?_⟩
  refine ⟨batch, 32, raw, ?_, ?_, ?_, by omega⟩
  · rw [w.slice 8 152 (by omega)]
    exact msg
  · rw [Nat.add_assoc]
    exact w.readBody_at aligned read
  · exact TimestampBatch.decodeBatch_congr wf rawWf same.symm (decode_body b x y nullable)

theorem emit_threeRow_middleNull {binding : TimestampBatch.Binding} {schema : KBytes}
    (nullable : binding.nullable = true)
    (written : emitSchema {} binding = .ok schema)
    (wf : schema.wf = true) (x y : Int64) :
    let column := [some (binding.metadata.decode x), none, some (binding.metadata.decode y)]
    ∃ record : KBytes,
      let wire := schema ++ (record ++ StreamWriter.eos)
      record.len = 192 ∧ TimestampBatch.Writer.emitRecord {} binding column = .ok record ∧
      Internal.serialize {} binding [column] = .ok wire ∧
      TimestampStream.read {} wire = .ok ⟨binding, [column]⟩ ∧
      emit {} binding [column] = .ok wire := by
  let column := slots binding x y
  let record := frame binding x y
  let wire := schema ++ (record ++ StreamWriter.eos)
  have emitted : TimestampBatch.Writer.emitRecord {} binding column = .ok record :=
    record_emit binding x y nullable
  have serialized : Internal.serialize {} binding [column] = .ok wire := by
    have rows : column.length = 3 := rfl
    simp [Internal.serialize, Body.checkBudget, rows, written, Internal.emitRecord, emitted,
      Bind.bind, Except.bind, Except.mapError, Pure.pure, Except.pure, wire]
  obtain ⟨size, fields, envelope, msg, bound, next⟩ :=
    (TimestampStream.readSchema_iff ..).1 (emitSchema_readback written)
  have aligned : schema.len % 8 = 0 := by
    obtain ⟨_, _, _, _, _, _, padded, _⟩ := (readEnvelope_iff _ _ _ _ wf).1 envelope
    omega
  have head : TimestampStream.readSchema {} wire = .ok (binding, schema.len) := by
    let w : StreamWriter.Window schema wire 0 := .left .self (record ++ StreamWriter.eos)
    apply (TimestampStream.readSchema_iff ..).2
    refine ⟨size, fields, w.readEnvelope_at (by decide) wf envelope, ?_, bound, next⟩
    rw [w.slice 8 size (by omega)]
    exact msg
  let w : StreamWriter.Window record wire schema.len := .right schema (.left .self StreamWriter.eos)
  obtain ⟨recordWf, extent, envelope, decoded⟩ := record_at binding x y nullable w aligned
  change record.len = 192 at extent
  have eosWf : StreamWriter.eos.wf = true := by decide
  have suffix : TimestampStream.BatchesWire {} wire binding ({} : Limits).batches
      schema.len [column] := by
    let endWindow : StreamWriter.Window StreamWriter.eos wire (schema.len + record.len) :=
      .right schema (.right record .self)
    have eos := endWindow.readEnvelope_at (by omega) eosWf (StreamWriter.read_eos {})
    rw [extent] at eos
    refine .next envelope decoded (.eos eos ?_)
    change schema.len + 192 + 8 = schema.len + (record.len + 8)
    omega
  have readback : TimestampStream.read {} wire = .ok ⟨binding, [column]⟩ :=
    (TimestampStream.read_iff ..).2
      ⟨KBytes.wf_append wf (KBytes.wf_append recordWf eosWf), schema.len, head, suffix⟩
  exact ⟨record, extent, emitted, serialized, readback,
    emit_of_serialize_of_readback serialized readback⟩

end Silmaril.Proofs.Formats.Arrow.TimestampStream.Writer
