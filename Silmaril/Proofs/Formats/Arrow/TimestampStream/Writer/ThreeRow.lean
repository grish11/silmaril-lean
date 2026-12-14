module

public import Silmaril.Formats.Arrow.TimestampStream.Writer.Defs
import Silmaril.Proofs.Formats.Arrow.TimestampStream.Writer.RoundTrip
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Formats.Arrow.MetadataWriter.Thms
import Silmaril.Formats.Arrow.MetadataWriter.Record.Thms
import Silmaril.Formats.Arrow.StreamWriter.Thms
import Silmaril.Formats.Arrow.StreamWriter.Window.Thms
import Silmaril.Formats.Arrow.TimestampBatch.Thms
import Silmaril.Formats.Arrow.TimestampBatch.Writer.Thms
import Silmaril.Formats.Arrow.TimestampStream.Thms
import Silmaril.Formats.Arrow.Writer.Thms
import Silmaril.Formats.Parquet.Plain.Thms
import Silmaril.Numeric.Timestamp.Thms
import Silmaril.Prelude.Bytes.Equiv.Thms

/-! Three rows determine the buffer layout. Only the field node's null count
varies in the record metadata. Bitmap recovery works at any row count. -/

public section

namespace Silmaril.Proofs.Formats.Arrow.TimestampStream.Writer

open Silmaril.Formats Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.TimestampStream.Writer
open Silmaril.Numeric.Timestamp (Ticks)

private theorem place_from {b : TimestampBatch.Binding} (bitmap : KBytes)
    (column : TimestampBatch.Column b) (start : Nat)
    (bits : ∀ i (hi : i < column.length),
      Body.validAt bitmap (start + i) = some column[i].isSome) :
    ((column.map (·.getD ⟨0⟩)).zipIdx start).mapM (TimestampBatch.place bitmap) =
      .ok column := by
  induction column generalizing start with
  | nil => rfl
  | cons head tail ih =>
    have first : Body.validAt bitmap start = some head.isSome := bits 0 (by simp)
    have placed : TimestampBatch.place (binding := b) bitmap (head.getD ⟨0⟩, start) =
        .ok head := by
      unfold TimestampBatch.place
      rw [first]
      cases head <;> rfl
    have rest := ih (start + 1) (by
      intro i hi
      rw [Nat.add_assoc, Nat.add_comm 1 i]
      exact bits (i + 1) (by simp [hi]))
    rw [List.map_cons, List.zipIdx_cons, List.mapM_cons, placed, rest]
    rfl

theorem place_of_bitmap_bytes {binding : TimestampBatch.Binding}
    (column : TimestampBatch.Column binding) (bitmap : KBytes)
    (wf : bitmap.wf = true) (same : bitmap.toList = (Arrow.Writer.emitBitmap column).toList) :
    (column.map (·.getD ⟨0⟩)).zipIdx.mapM (TimestampBatch.place bitmap) = .ok column := by
  have valid : (Arrow.Writer.emitBitmap column).wf = true := Arrow.Writer.emitWords_wf _ _
  apply place_from
  intro i hi
  rw [Nat.zero_add, ← Arrow.Writer.emitBitmap_valid _ i hi]
  unfold Body.validAt
  rw [KBytes.len_eq_of_equiv wf valid same, KBytes.get?_congr wf valid same]

private def slots (b : TimestampBatch.Binding) (xs : List (Option Int64)) :
    TimestampBatch.Column b := xs.map (Option.map b.metadata.decode)

private def words (xs : List (Option Int64)) := xs.map (·.getD 0)
private def values (xs : List (Option Int64)) := Parquet.Plain.encodeInt64 (words xs)
private def payload (xs : List (Option Int64)) :=
  Arrow.Writer.emitWords 1 ((values xs).data.toList.map UInt8.toNat)

private def batch (n : Nat) : RecordBatch := ⟨3, [⟨3, n⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩
private def message (n : Nat) : Message := ⟨.recordBatch (batch n), 32⟩
private def metadata (n : Nat) := MetadataWriter.Wire.batchBytes (batch n) 32

private theorem metadata_emit {n : Nat} (bound : n ≤ 3) :
    MetadataWriter.emit {} (message n) = .ok (metadata n) := by
  have domain : MetadataWriter.checkDomain {} (message n) = .ok () := by
    simp [MetadataWriter.checkDomain, message, batch, Pure.pure, Except.pure]
    omega
  have serialized : MetadataWriter.serialize {} (message n) = .ok (metadata n) := by
    unfold MetadataWriter.serialize
    rw [domain]
    rfl
  exact MetadataWriter.emit_of_serialize_of_readback serialized
    (MetadataWriter.readMessage_record_of_serialize serialized)

private theorem filled (b : TimestampBatch.Binding) (xs : List (Option Int64)) :
    (slots b xs).map (·.getD ⟨0⟩) = (words xs).map b.metadata.decode := by
  simp only [slots, words, List.map_map]
  apply List.map_congr_left
  intro x _
  cases x <;> rfl

private theorem encode (b : TimestampBatch.Binding) (xs : List (Option Int64)) :
    b.metadata.encodeBufferLE ((slots b xs).map (·.getD ⟨0⟩)) = .ok (values xs) := by
  have encodeWords (ws : List Int64) :
      (ws.map b.metadata.decode).mapM (fun t => t.toInt64 b.metadata.unit) = .ok ws := by
    induction ws with
    | nil => rfl
    | cons v vs ih =>
      rw [List.map_cons, List.mapM_cons, ih]
      simp [ColumnarTimestamp.Arrow.Metadata.decode, Ticks.toInt64_ofInt64, Bind.bind, Except.bind,
        Pure.pure, Except.pure]
  rw [filled]
  unfold ColumnarTimestamp.Arrow.Metadata.encodeBufferLE ColumnarTimestamp.Wire.encodeLE
  rw [encodeWords]
  rfl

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

private theorem payload_len (xs : List (Option Int64)) : (payload xs).len = 8 * xs.length := by
  rw [payload, Arrow.Writer.emitWords_length, Nat.one_mul, List.length_map, bytes_list]
  change (values xs).toList.length = _
  rw [Bytes.length_toList, values, Parquet.Plain.encodeInt64, Parquet.Plain.encodeWords,
    Bytes.length_ofList]
  simp [Parquet.Plain.writeUInt64Word, KBytes.unpack, words, Function.comp_def]
  induction xs <;> simp_all [Nat.mul_succ, Nat.add_comm]

private def pieces (b : TimestampBatch.Binding) (xs : List (Option Int64)) :=
  [Arrow.Writer.emitBitmap (slots b xs), payload xs]

private def packed (b : TimestampBatch.Binding) (xs : List (Option Int64)) :=
  Arrow.Writer.packBuffers 0 (pieces b xs)

private theorem pieces_wf (b : TimestampBatch.Binding) (xs : List (Option Int64)) :
    ∀ piece ∈ pieces b xs, piece.wf = true := by
  simp [pieces, Arrow.Writer.emitBitmap, payload, Arrow.Writer.emitWords_wf]

private def nulls (b : TimestampBatch.Binding) (xs : List (Option Int64)) :=
  (slots b xs).countP Option.isNone

private theorem nulls_le (b : TimestampBatch.Binding) (xs : List (Option Int64))
    (rows : xs.length = 3) : nulls b xs ≤ 3 :=
  List.countP_le_length.trans (by simp [slots, rows])

private theorem body_len (b : TimestampBatch.Binding) (xs : List (Option Int64))
    (rows : xs.length = 3) :
    (packed b xs).2.len = 32 := by
  rw [packed, Arrow.Writer.packBuffers_length]
  simp [pieces, Arrow.Writer.emitBitmap_length, slots, payload_len, rows, Arrow.Writer.padding]

private theorem buffers (b : TimestampBatch.Binding) (xs : List (Option Int64))
    (rows : xs.length = 3) :
    (packed b xs).1 = (batch (nulls b xs)).buffers := by
  simp [packed, pieces, Arrow.Writer.packBuffers, Arrow.Writer.emitBitmap_length, slots,
    payload_len, rows, Arrow.Writer.padding, batch]

private theorem body_slices (b : TimestampBatch.Binding) (xs : List (Option Int64))
    (rows : xs.length = 3) :
    let body := (packed b xs).2
    body.slice 0 1 ≈ Arrow.Writer.emitBitmap (slots b xs) ∧
      (body.slice 8 24).toByteArray = (values xs).data := by
  let body := (packed b xs).2
  have wf : body.wf = true := Arrow.Writer.packBuffers_wf 0 _ (pieces_wf b xs)
  have len : body.len = 32 := body_len b xs rows
  have h : Arrow.Writer.PackedWire body.toList 0 (pieces b xs) (packed b xs).1 :=
    Arrow.Writer.packBuffers_exact _ (pieces_wf b xs)
  rw [buffers b xs rows] at h
  simp only [Arrow.Writer.PackedWire, pieces, batch, Arrow.Writer.emitBitmap_length,
    payload_len, slots, List.length_map, rows] at h
  obtain ⟨_, bitmap, _, data, _⟩ := h
  constructor
  · change (body.slice 0 1).toList = _
    rw [KBytes.toList_slice _ _ _ wf (by omega)]
    exact bitmap
  · apply ByteArray.ext
    apply Array.toList_inj.mp
    change (body.slice 8 24).toList = _
    rw [KBytes.toList_slice _ _ _ wf (by omega)]
    change (body.toList.drop 8).take 24 = (payload xs).toList at data
    rw [data, payload, Arrow.Writer.emitBytes_bytes, bytes_list]

private theorem decode_body (b : TimestampBatch.Binding) (xs : List (Option Int64))
    (rows : xs.length = 3) (nullable : b.nullable = true) :
    TimestampBatch.decodeBatch {} b (message (nulls b xs)) (packed b xs).2 = .ok (slots b xs) := by
  let body := (packed b xs).2
  let bitmap := body.slice 0 1
  let n := nulls b xs
  have count : n ≤ 3 := nulls_le b xs rows
  have wf : body.wf = true := Arrow.Writer.packBuffers_wf 0 _ (pieces_wf b xs)
  have len : body.len = 32 := body_len b xs rows
  have wfBitmap : bitmap.wf = true := KBytes.wf_slice body 0 1 wf (by omega)
  obtain ⟨bits, data⟩ := body_slices b xs rows
  have size : bitmap.len = 1 := by
    have valid : (Arrow.Writer.emitBitmap (slots b xs)).wf = true := Arrow.Writer.emitWords_wf _ _
    rw [KBytes.len_eq_of_equiv wfBitmap valid bits]
    simp [Arrow.Writer.emitBitmap_length, slots, rows]
  have view : TimestampBatch.batchView {} b (message n) body =
      .ok ⟨⟨3, n⟩, bitmap, values xs⟩ := by
    change (body.slice 8 24).toByteArray = _ at data
    simp [TimestampBatch.batchView, message, batch, wf, len, nullable, count, Body.sliceBuffer,
      Body.BitmapExtent, bitmap, data, size]
    decide
  have decoded : b.metadata.decodeBufferLE 3 (values xs) =
      .ok ((slots b xs).map (·.getD ⟨0⟩)) := by
    have h := Parquet.Plain.decodeInt64_encodeInt64 (words xs)
    have lenWords : (words xs).length = 3 := by simp [words, rows]
    rw [lenWords] at h
    unfold ColumnarTimestamp.Arrow.Metadata.decodeBufferLE ColumnarTimestamp.Wire.decodeLE
    rw [values, h, filled]
    rfl
  have placed := place_of_bitmap_bytes (slots b xs) bitmap wfBitmap bits
  change TimestampBatch.decodeBatch {} b (message n) body = _
  unfold TimestampBatch.decodeBatch
  rw [view]
  simp [decoded, placed, n, nulls, Except.mapError,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

private def frame (b : TimestampBatch.Binding) (xs : List (Option Int64)) :=
  let md := metadata (nulls b xs)
  StreamWriter.envelopeBytes md.len ++ (md ++ (packed b xs).2)

private theorem record_emit (b : TimestampBatch.Binding) (xs : List (Option Int64))
    (rows : xs.length = 3) (nullable : b.nullable = true) :
    TimestampBatch.Writer.emitRecord {} b (slots b xs) = .ok (frame b xs) := by
  have count : (slots b xs).length = 3 := by simp [slots, rows]
  apply TimestampBatch.Writer.emitRecord_of_encodedValues
    (encoded := values xs) (metadata := metadata (nulls b xs))
    (by decide) (by simp [count]) (.inl nullable) (encode b xs)
    (by change (payload xs).len = _; rw [count, payload_len, rows])
    (by simp [count, Arrow.Writer.padding])
  change MetadataWriter.emit {} ⟨.recordBatch ⟨_, [⟨_, _⟩], (packed b xs).1⟩,
    (packed b xs).2.len⟩ = .ok (metadata (nulls b xs))
  rw [buffers b xs rows, body_len b xs rows, count]
  exact metadata_emit (nulls_le b xs rows)

private theorem record_at (b : TimestampBatch.Binding) (xs : List (Option Int64))
    (rows : xs.length = 3) (nullable : b.nullable = true) {wire : KBytes} {start : Nat}
    (w : StreamWriter.Window (frame b xs) wire start) (aligned : start % 8 = 0) :
    (frame b xs).wf = true ∧ (frame b xs).len = 192 ∧
      readEnvelope {} wire start = .ok (.metadata 152) ∧
      TimestampStream.readBatch {} wire b start 152 = .ok (slots b xs, start + 192) := by
  let body := (packed b xs).2
  have wf : body.wf = true := Arrow.Writer.packBuffers_wf 0 _ (pieces_wf b xs)
  have len : body.len = 32 := body_len b xs rows
  have checked : StreamWriter.checkBody {} (message (nulls b xs)) body = .ok () := by
    simp [StreamWriter.checkBody, message, len, wf]
  have framed : StreamWriter.emitFrame {} (message (nulls b xs)) body = .ok (frame b xs) :=
    StreamWriter.emitFrame_of_metadata checked (metadata_emit (nulls_le b xs rows))
  obtain ⟨fwf, flen, env, msg, raw, read, same⟩ := StreamWriter.emitFrame_exact framed
  change (frame b xs).len = 192 at flen
  change readBody {} (frame b xs) 160 32 = .ok raw at read
  have rawWf : raw.wf = true := by
    obtain ⟨_, _, _, bound, eq⟩ := (readBody_iff ..).1 read
    rw [eq]
    exact KBytes.wf_slice _ _ _ fwf bound
  refine ⟨fwf, flen, w.readEnvelope_at aligned fwf env, (TimestampStream.readBatch_iff ..).2 ?_⟩
  refine ⟨batch (nulls b xs), 32, raw, ?_, ?_, ?_, by omega⟩
  · rw [w.slice 8 152 (by omega)]
    exact msg
  · rw [Nat.add_assoc]
    exact w.readBody_at aligned read
  · exact TimestampBatch.decodeBatch_congr wf rawWf same.symm (decode_body b xs rows nullable)

theorem emit_threeRow {binding : TimestampBatch.Binding} {schema : KBytes}
    (nullable : binding.nullable = true)
    (written : emitSchema {} binding = .ok schema)
    (wf : schema.wf = true) (xs : List (Option Int64)) (rows : xs.length = 3) :
    let column := xs.map (Option.map binding.metadata.decode)
    ∃ record : KBytes,
      let wire := schema ++ (record ++ StreamWriter.eos)
      record.len = 192 ∧ TimestampBatch.Writer.emitRecord {} binding column = .ok record ∧
      Internal.serialize {} binding [column] = .ok wire ∧
      TimestampStream.read {} wire = .ok ⟨binding, [column]⟩ ∧
      emit {} binding [column] = .ok wire := by
  let column := slots binding xs
  let record := frame binding xs
  let wire := schema ++ (record ++ StreamWriter.eos)
  have emitted : TimestampBatch.Writer.emitRecord {} binding column = .ok record :=
    record_emit binding xs rows nullable
  have serialized : Internal.serialize {} binding [column] = .ok wire := by
    have count : column.length = 3 := by simp [column, slots, rows]
    simp [Internal.serialize, Body.checkBudget, count, written, Internal.emitRecord, emitted,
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
  obtain ⟨recordWf, extent, envelope, decoded⟩ := record_at binding xs rows nullable w aligned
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
