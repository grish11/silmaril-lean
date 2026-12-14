module

public import Silmaril.Formats.Feather.V1.Physical.Defs
public import Silmaril.Data.IncludeBytes
public meta import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Feather.V1.Physical.Thms
import Silmaril.Formats.TimeSeriesTimestamp.Thms
import Silmaril.Numeric.Timestamp.Thms
import Silmaril.Formats.Arrow.MetadataWriter.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Formats.Arrow.StreamWriter.Thms
import Silmaril.Formats.Arrow.StreamWriter.Window.Thms
import Silmaril.Formats.Arrow.TimestampBatch.Thms
import Silmaril.Formats.Arrow.TimestampBatch.Writer.Thms
import Silmaril.Formats.Arrow.TimestampStream.Thms
import Silmaril.Formats.Arrow.TimestampStream.Writer.Thms
import Silmaril.Prelude.Bytes.Thms
public import Silmaril.Formats.TimeSeriesTimestamp.Defs

@[expose] public section

/-! The PyArrow 26.0.1 `write_feather(..., version=1)` fixture
`tests/formats/feather-v1/temporal.feather` (720 bytes) has three rows and
these columns:

* `at : timestamp[ns, tz=UTC]`, stored as `INT64` with `TimestampMetadata`
  (unit 3, timezone `"UTC"`): `-1`, null, `1700000000123456789`;
* `naive : timestamp[s]`, stored as `INT64` with `TimestampMetadata` (unit 0,
  no timezone): `0`, `86400`, null;
* `day : date32`, stored as `INT32` with `DateMetadata`: `-719162`, null,
  `19000`;
* `clock : time32[ms]`, stored as `INT32` with `TimeMetadata` (unit 1): `0`,
  `86399999`, null;
* `note : large_utf8`: `"x"`, null, `""`.

The metadata is at 168 with length 544. The cells are the stored integers.
Nothing here converts them to instants, dates or times of day. -/

namespace Silmaril.Formats.Feather.V1.Physical.TemporalExamples

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Feather.V1
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000

def fixture : KBytes :=
  let raw : ByteArray :=
    include_bytes "../../../../../tests/formats/feather-v1/temporal.feather"
  .leaf raw.size (KBytes.leVal raw.data.toList)

abbrev Framed (input : KBytes) : Prop :=
  input.len = 720 ∧ input.wf = true ∧ (input.slice 168 544).wf = true ∧
    (input.slice 168 544).toList = (input.toList.drop 168).take 544 ∧
    input.read 712 4 = 544 ∧ input.read 0 4 = magic ∧ input.read 716 4 = magic

def frame (input : KBytes) (framed : Framed input) : LegacyFraming input :=
  have ⟨len, wf, metadataWf, exact, word, header, footer⟩ := framed
  { metadataStart := 168
    metadataLength := 544
    metadataBytes := input.slice 168 544
    minimumSize := by omega
    inputWf := wf
    metadataPositive := by decide
    metadataStartBound := by decide
    metadataBounds := by omega
    metadataDisjoint := by omega
    metadataWf := metadataWf
    metadataExact := exact
    metadataLengthWord := by rw [len]; exact word
    header := header
    footer := by rw [len]; exact footer }

def fixtureFraming : LegacyFraming fixture := frame fixture (by decide)

def expected : List PhysicalColumn := [
  ⟨"at", .int64, .temporal (.timestamp 3 "UTC")
    [some (.int64 (-1)), none, some (.int64 1700000000123456789)]⟩,
  ⟨"naive", .int64, .temporal (.timestamp 0 "")
    [some (.int64 0), some (.int64 86400), none]⟩,
  ⟨"day", .int32, .temporal .date [some (.int32 (-719162)), none, some (.int32 19000)]⟩,
  ⟨"clock", .int32, .temporal (.time 1) [some (.int32 0), some (.int32 86399999), none]⟩,
  ⟨"note", .largeUtf8, .variable [some ⟨#[0x78]⟩, none, some ⟨#[]⟩]⟩]

/-- A typed instant observation of the first timestamp column, preserving the
stored Feather V1 metadata and the nullable row order. -/
def expectedAtObserved : TimeSeriesTimestamp.FeatherV1.TimestampColumnObservation :=
  ⟨"at", .timestamp 3 "UTC",
    [some (Silmaril.Numeric.Timestamp.Ticks.ofInt64 .utcInstant .nanosecond (-1)).denote,
      none,
      some
        (Silmaril.Numeric.Timestamp.Ticks.ofInt64 .utcInstant .nanosecond
          1700000000123456789).denote]⟩

/-- A checked Arrow timestamp observation with the same unit, timezone, nulls,
and signed ticks as the fixture's first Feather V1 timestamp column. -/
def expectedAtArrowBinding : Formats.Arrow.TimestampBatch.Binding :=
  ⟨"at", true, TimeSeriesTimestamp.Arrow.utc .nanosecond⟩

def expectedAtArrowSlots : Formats.Arrow.TimestampBatch.Column expectedAtArrowBinding :=
  [some (expectedAtArrowBinding.metadata.decode (-1)), none,
    some (expectedAtArrowBinding.metadata.decode 1700000000123456789)]

/-- The thin direct adapter produces exactly the existing nullable single-batch
Arrow TIMESTAMP writer input for the fixture's first timestamp column. -/
def expectedAtArrowObservation : Formats.Arrow.TimestampBatch.Observation :=
  ⟨expectedAtArrowBinding, expectedAtArrowSlots⟩

/-- The concrete UTC-nanosecond timestamp Schema metadata emitted for the
fixture's Arrow binding is exactly the shared FlatBuffer writer-fragment
construction for the one-field `at` schema. This is a fixture-specific raw
representation theorem, not a general writer normal-form law. -/
theorem expectedAtArrowBinding_schemaMetadata_exact :
    TimestampStream.Writer.Internal.schemaMetadata expectedAtArrowBinding =
      (Formats.Arrow.MetadataWriter.Wire.messagePrefix 1 56 0 ++
        Formats.Arrow.MetadataWriter.Wire.schemaPayloadOf
          [Formats.Arrow.MetadataWriter.Wire.fieldFragment "at" true 10
              (Formats.Arrow.MetadataWriter.Wire.words
                [Formats.Arrow.MetadataWriter.Wire.halfwords 8 12,
                  Formats.Arrow.MetadataWriter.Wire.halfwords 4 8, 8, 3, 12]) ++
            Formats.Arrow.MetadataWriter.Wire.words [3, 0x00435455]]) := by
  have hat : "at".utf8ByteSize = 2 := rfl
  have hbytes : List.map UInt8.toNat "at".toByteArray.data.toList = [97, 116] := by
    decide +kernel
  have hlen : (KBytes.ofChunks 1 2 [97, 116]).len = 2 := rfl
  simp [expectedAtArrowBinding,
    TimestampStream.Writer.Internal.schemaMetadata, TimestampStream.Writer.Internal.timestampField,
    TimestampStream.Writer.Internal.timestampType, TimestampStream.Writer.Internal.utcString,
    TimestampStream.Writer.Internal.nameFragmentSize, TimestampStream.Writer.Internal.unitCode,
    Formats.TimeSeriesTimestamp.Arrow.utc,
    Formats.Arrow.MetadataWriter.Wire.messagePrefix,
    Formats.Arrow.MetadataWriter.Wire.schemaPayloadOf,
    Formats.Arrow.MetadataWriter.Wire.fieldOffsets,
    Formats.Arrow.MetadataWriter.Wire.fieldFragment,
    Formats.Arrow.MetadataWriter.Wire.words,
    Formats.Arrow.MetadataWriter.Wire.longs,
    Formats.Arrow.MetadataWriter.Wire.halfwords,
    Formats.Arrow.MetadataWriter.Wire.pad,
    Writer.emitWords, Writer.padding, KBytes.zeros,
    hat, hbytes, hlen]

/-- The concrete UTC-nanosecond timestamp Schema metadata emitted for the
fixture's Arrow binding has exactly the canonical one-field UTC TIMESTAMP byte
content assembled directly from the shared FlatBuffer writer fragments. This is
an immediate byte-content corollary of the raw representation theorem above. -/
theorem expectedAtArrowBinding_schemaMetadata_toByteArray :
    (TimestampStream.Writer.Internal.schemaMetadata expectedAtArrowBinding).toByteArray =
      (Formats.Arrow.MetadataWriter.Wire.messagePrefix 1 56 0 ++
        Formats.Arrow.MetadataWriter.Wire.schemaPayloadOf
          [Formats.Arrow.MetadataWriter.Wire.fieldFragment "at" true 10
              (Formats.Arrow.MetadataWriter.Wire.words
                [Formats.Arrow.MetadataWriter.Wire.halfwords 8 12,
                  Formats.Arrow.MetadataWriter.Wire.halfwords 4 8, 8, 3, 12]) ++
            Formats.Arrow.MetadataWriter.Wire.words [3, 0x00435455]]).toByteArray := by
  simp [expectedAtArrowBinding_schemaMetadata_exact]

/-- The metadata reader accepts the exact UTC-nanosecond `at` Schema bytes
emitted for the fixture's Arrow timestamp binding, not just their byte-array
view. -/
theorem expectedAtArrowBinding_schemaMetadata_readMessage :
    SchemaReader.readMessage {}
      (TimestampStream.Writer.Internal.schemaMetadata expectedAtArrowBinding) =
      .ok ⟨.little, [⟨"at", true, .timestamp .nanosecond (some "UTC")⟩]⟩ := by
  rw [expectedAtArrowBinding_schemaMetadata_exact]
  have hat : "at".utf8ByteSize = 2 := rfl
  have hbytes : List.map UInt8.toNat "at".toByteArray.data.toList = [97, 116] := by
    decide +kernel
  have hlen : (KBytes.ofChunks 1 2 [97, 116]).len = 2 := rfl
  have hfieldFragmentLen :
      (KBytes.ofChunks 4 28 [1048588, 524292, 786441, 12, 32, 2561, 12] ++
        (KBytes.ofChunks 4 20 [786440, 524292, 8, 3, 12] ++
          (KBytes.ofChunks 4 4 [2] ++
            (KBytes.ofChunks 1 2 [97, 116] ++ KBytes.leaf 1 0)))).len = 55 := rfl
  simpa [Formats.Arrow.MetadataWriter.Wire.messagePrefix,
    Formats.Arrow.MetadataWriter.Wire.schemaPayloadOf,
    Formats.Arrow.MetadataWriter.Wire.fieldOffsets,
    Formats.Arrow.MetadataWriter.Wire.fieldFragment,
    Formats.Arrow.MetadataWriter.Wire.words,
    Formats.Arrow.MetadataWriter.Wire.longs,
    Formats.Arrow.MetadataWriter.Wire.halfwords,
    Formats.Arrow.MetadataWriter.Wire.pad,
    Writer.emitWords, Writer.padding, KBytes.zeros,
    hat, hbytes, hlen, hfieldFragmentLen] using
      (Formats.Arrow.SchemaReader.readMessage_flatWriterUtcNanosecondAt)

/-- Stripping the standard 8-byte IPC envelope from the actual framed UTC
nanosecond fixture schema leaves a metadata payload that the normalized Schema
reader accepts with the exact `at` descriptor. -/
theorem expectedAtArrowBinding_schemaFrame_readMessage :
    SchemaReader.readMessage {}
      ((StreamWriter.envelopeBytes (TimestampStream.Writer.Internal.schemaSize expectedAtArrowBinding) ++
          TimestampStream.Writer.Internal.schemaMetadata expectedAtArrowBinding).slice 8
        (TimestampStream.Writer.Internal.schemaSize expectedAtArrowBinding)) =
      .ok ⟨.little, [⟨"at", true, .timestamp .nanosecond (some "UTC")⟩]⟩ := by
  rw [StreamWriter.metadataPrefixWindow
    (positive := by decide)]
  rw [← TimestampStream.Writer.schemaMetadata_size expectedAtArrowBinding]
  rw [expectedAtArrowBinding_schemaMetadata_exact]
  have hat : "at".utf8ByteSize = 2 := rfl
  have hbytes : List.map UInt8.toNat "at".toByteArray.data.toList = [97, 116] := by
    decide +kernel
  have hlen : (KBytes.ofChunks 1 2 [97, 116]).len = 2 := rfl
  have hfieldFragmentLen :
      (KBytes.ofChunks 4 28 [1048588, 524292, 786441, 12, 32, 2561, 12] ++
        (KBytes.ofChunks 4 20 [786440, 524292, 8, 3, 12] ++
          (KBytes.ofChunks 4 4 [2] ++
            (KBytes.ofChunks 1 2 [97, 116] ++ KBytes.leaf 1 0)))).len = 55 := rfl
  simpa [Formats.Arrow.MetadataWriter.Wire.messagePrefix,
    Formats.Arrow.MetadataWriter.Wire.schemaPayloadOf,
    Formats.Arrow.MetadataWriter.Wire.fieldOffsets,
    Formats.Arrow.MetadataWriter.Wire.fieldFragment,
    Formats.Arrow.MetadataWriter.Wire.words,
    Formats.Arrow.MetadataWriter.Wire.longs,
    Formats.Arrow.MetadataWriter.Wire.halfwords,
    Formats.Arrow.MetadataWriter.Wire.pad,
    Writer.emitWords, Writer.padding, KBytes.zeros,
    hat, hbytes, hlen, hfieldFragmentLen] using
      (Formats.Arrow.SchemaReader.readMessage_flatWriterUtcNanosecondAt_fullSlice)

/-- The actual framed Schema bytes for the fixture's UTC nanosecond Arrow
binding are accepted by the stream Schema reader and consume the whole frame. -/
theorem expectedAtArrowBinding_schemaFrame_readSchema :
    TimestampStream.readSchema {}
      (StreamWriter.envelopeBytes (TimestampStream.Writer.Internal.schemaSize expectedAtArrowBinding) ++
        TimestampStream.Writer.Internal.schemaMetadata expectedAtArrowBinding) =
      .ok ⟨expectedAtArrowBinding,
        (StreamWriter.envelopeBytes (TimestampStream.Writer.Internal.schemaSize expectedAtArrowBinding) ++
          TimestampStream.Writer.Internal.schemaMetadata expectedAtArrowBinding).len⟩ := by
  refine TimestampStream.Writer.readSchema_of_reader ?_ ?_ expectedAtArrowBinding_schemaFrame_readMessage
  · decide
  · decide

/-- The existing `emitSchema` gate succeeds on the actual fixture binding and
returns exactly the standard envelope followed by the emitted UTC TIMESTAMP
schema metadata. -/
theorem expectedAtArrowBinding_emitSchema :
    TimestampStream.Writer.emitSchema {} expectedAtArrowBinding =
      .ok (StreamWriter.envelopeBytes (TimestampStream.Writer.Internal.schemaSize expectedAtArrowBinding) ++
        TimestampStream.Writer.Internal.schemaMetadata expectedAtArrowBinding) := by
  refine TimestampStream.Writer.emitSchema_of_supported_of_reader ?_ ?_ ?_ ?_
    expectedAtArrowBinding_schemaFrame_readMessage
  · exact Or.inr rfl
  · decide
  · decide
  · decide

private def expectedAtArrowRecordBody : KBytes :=
  KBytes.ofChunks 1 1 [5] ++
    (KBytes.zeros 7 ++ KBytes.ofChunks 1 24
      [255, 255, 255, 255, 255, 255, 255, 255,
        0, 0, 0, 0, 0, 0, 0, 0,
        21, 205, 133, 61, 254, 156, 151, 23])

private def expectedAtArrowRecordMetadata : KBytes :=
  KBytes.ofChunks 1 152
    [24, 0, 0, 0, 12, 0, 24, 0, 4, 0, 6, 0, 8, 0, 16, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 4, 0, 3, 0,
      32, 0, 0, 0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0,
      10, 0, 24, 0, 8, 0, 16, 0, 20, 0, 0, 0, 0, 0, 0, 0,
      16, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0,
      12, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
      3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      1, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0,
      24, 0, 0, 0, 0, 0, 0, 0]

private def expectedAtArrowRecordFrame : KBytes :=
  StreamWriter.envelopeBytes expectedAtArrowRecordMetadata.len ++
    (expectedAtArrowRecordMetadata ++ expectedAtArrowRecordBody)

private def expectedAtArrowRecordEncoded : Formats.Bytes :=
  Formats.Bytes.ofList
    [255, 255, 255, 255, 255, 255, 255, 255,
      0, 0, 0, 0, 0, 0, 0, 0,
      21, 205, 133, 61, 254, 156, 151, 23]

private theorem expectedAtArrowRecordEncoded_bytes :
    expectedAtArrowRecordEncoded.data.toList.map UInt8.toNat =
      [255, 255, 255, 255, 255, 255, 255, 255,
        0, 0, 0, 0, 0, 0, 0, 0,
        21, 205, 133, 61, 254, 156, 151, 23] := by
  decide +kernel

private theorem expectedAtArrowBinding_recordEncode_ok :
    expectedAtArrowBinding.metadata.encodeBufferLE
      (expectedAtArrowSlots.map (·.getD ⟨0⟩)) = .ok expectedAtArrowRecordEncoded := by
  have hzeroTicks :
      ({ticks := 0} : Silmaril.Numeric.Timestamp.Ticks .utcInstant .nanosecond) =
        Silmaril.Numeric.Timestamp.Ticks.ofInt64 .utcInstant .nanosecond 0 := by
    simp [Silmaril.Numeric.Timestamp.Ticks.ofInt64]
  have hvals :
      (do
        let __do_lift ← Except.ok (-1)
        let a ← ({ticks := 0} : Silmaril.Numeric.Timestamp.Ticks .utcInstant .nanosecond).toInt64 .nanosecond
        Except.ok [__do_lift, a, 1700000000123456789] :
          Except Silmaril.Numeric.Timestamp.ConversionError (List Int64)) =
      .ok [-1, 0, 1700000000123456789] := by
    rw [hzeroTicks, Silmaril.Numeric.Timestamp.Ticks.toInt64_ofInt64]
    rfl
  have henc :
      Formats.Parquet.Plain.encodeInt64 [-1, 0, 1700000000123456789] =
        expectedAtArrowRecordEncoded := by
    decide +kernel
  unfold Silmaril.Formats.ColumnarTimestamp.Arrow.Metadata.encodeBufferLE
    Silmaril.Formats.ColumnarTimestamp.Wire.encodeLE
  have hmap :
      (Except.map Formats.Parquet.Plain.encodeInt64
        ((do
          let __do_lift ← Except.ok (-1)
          let a ← ({ticks := 0} : Silmaril.Numeric.Timestamp.Ticks .utcInstant .nanosecond).toInt64 .nanosecond
          Except.ok [__do_lift, a, 1700000000123456789] :
            Except Silmaril.Numeric.Timestamp.ConversionError (List Int64))) :
          Except Silmaril.Numeric.Timestamp.ConversionError Formats.Bytes) =
        Except.map Formats.Parquet.Plain.encodeInt64 (.ok [-1, 0, 1700000000123456789]) := by
    exact congrArg (Except.map Formats.Parquet.Plain.encodeInt64) hvals
  exact hmap.trans (by simpa [henc])

private theorem expectedAtArrowBinding_recordMetadataEmit_literal :
    MetadataWriter.emit {} ⟨.recordBatch ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩, 32⟩ =
      .ok (MetadataWriter.Wire.batchBytes ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩ 32) := by
  refine MetadataWriter.emit_of_serialize_of_readback ?_ ?_
  · unfold MetadataWriter.serialize
    have hdomain :
        MetadataWriter.checkDomain {} ⟨.recordBatch ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩, 32⟩ =
          .ok () := by
      unfold MetadataWriter.checkDomain
      simp [Pure.pure, Except.pure]
    rw [hdomain]
    change (if 2147483648 ≤
        MetadataWriter.wireSize ⟨.recordBatch ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩, 32⟩ then
      Except.error (.malformed Malformed.metadataLength)
    else if 1048576 <
        MetadataWriter.wireSize ⟨.recordBatch ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩, 32⟩ then
      Except.error (.limit Resource.metadataBytes)
    else Except.ok
      (MetadataWriter.encode ⟨.recordBatch ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩, 32⟩)) = _
    rw [show MetadataWriter.wireSize
      ⟨.recordBatch ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩, 32⟩ = 152 by rfl]
    simp [MetadataWriter.encode]
  · simpa [MetadataWriter.Wire.batchBytes,
      MetadataWriter.Wire.batchPayload,
      MetadataWriter.Wire.batchVectors,
      MetadataWriter.Wire.messagePrefix,
      MetadataWriter.Wire.words,
      MetadataWriter.Wire.longs,
      MetadataWriter.Wire.halfwords,
      Writer.emitWords] using
        (Formats.Arrow.readMessage_flatWriterThreeRowOneNullInt64Record_fullSlice)

private theorem expectedAtArrowBinding_recordMessage_exact :
    let payload := Writer.emitWords 1
      [255, 255, 255, 255, 255, 255, 255, 255,
        0, 0, 0, 0, 0, 0, 0, 0,
        21, 205, 133, 61, 254, 156, 151, 23]
    let (_buffers, body) := Writer.packBuffers 0 [Writer.emitBitmap expectedAtArrowSlots, payload]
    let node : FieldNode := ⟨expectedAtArrowSlots.length, expectedAtArrowSlots.countP Option.isNone⟩
    let message : Message := ⟨.recordBatch ⟨expectedAtArrowSlots.length, [node], _buffers⟩, body.len⟩
    message = ⟨.recordBatch ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩, 32⟩ := by
  decide +kernel

/-- The metadata writer gate succeeds on the exact first UTC nanosecond
RecordBatch message derived from the fixture's actual validity bitmap and
payload writer fragments, and returns the corresponding shared
`MetadataWriter.Wire.batchBytes` fragment. -/
theorem expectedAtArrowBinding_recordMetadata_emit :
    let payload := Writer.emitWords 1
      [255, 255, 255, 255, 255, 255, 255, 255,
        0, 0, 0, 0, 0, 0, 0, 0,
        21, 205, 133, 61, 254, 156, 151, 23]
    let (_buffers, body) := Writer.packBuffers 0 [Writer.emitBitmap expectedAtArrowSlots, payload]
    let node : FieldNode := ⟨expectedAtArrowSlots.length, expectedAtArrowSlots.countP Option.isNone⟩
    let message : Message := ⟨.recordBatch ⟨expectedAtArrowSlots.length, [node], _buffers⟩, body.len⟩
    MetadataWriter.emit {} message =
      .ok (MetadataWriter.Wire.batchBytes ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩ 32) := by
  have hmessage :
      (let payload := Writer.emitWords 1
          [255, 255, 255, 255, 255, 255, 255, 255,
            0, 0, 0, 0, 0, 0, 0, 0,
            21, 205, 133, 61, 254, 156, 151, 23]
        let (_buffers, body) := Writer.packBuffers 0 [Writer.emitBitmap expectedAtArrowSlots, payload]
        let node : FieldNode := ⟨expectedAtArrowSlots.length, expectedAtArrowSlots.countP Option.isNone⟩
        let message : Message := ⟨.recordBatch ⟨expectedAtArrowSlots.length, [node], _buffers⟩, body.len⟩
        message) =
        ⟨.recordBatch ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩, 32⟩ :=
    expectedAtArrowBinding_recordMessage_exact
  simpa [hmessage] using expectedAtArrowBinding_recordMetadataEmit_literal

/-- The actual TIMESTAMP RecordBatch writer path for the fixture succeeds on
its first Arrow observation batch and returns the standard Arrow IPC record
frame built from the admitted metadata fragment and the packed validity/payload
body assembled from the real writer components. -/
theorem expectedAtArrowBinding_emitRecord :
    let payload := Writer.emitWords 1
      [255, 255, 255, 255, 255, 255, 255, 255,
        0, 0, 0, 0, 0, 0, 0, 0,
        21, 205, 133, 61, 254, 156, 151, 23]
    let (_buffers, body) := Writer.packBuffers 0 [Writer.emitBitmap expectedAtArrowSlots, payload]
    let metadata := MetadataWriter.Wire.batchBytes ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩ 32
    TimestampBatch.Writer.emitRecord {} expectedAtArrowBinding expectedAtArrowSlots =
      .ok (StreamWriter.envelopeBytes metadata.len ++ (metadata ++ body)) := by
  have h := TimestampBatch.Writer.emitRecord_of_encodedValues
    (limits := {}) (binding := expectedAtArrowBinding) (slots := expectedAtArrowSlots)
    (encoded := expectedAtArrowRecordEncoded)
    (metadata := MetadataWriter.Wire.batchBytes ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩ 32)
    (by decide)
    (by decide)
    (Or.inl rfl)
    expectedAtArrowBinding_recordEncode_ok
    (by
      rw [expectedAtArrowRecordEncoded_bytes]
      rfl)
    (by decide)
    (by
      rw [expectedAtArrowRecordEncoded_bytes]
      exact expectedAtArrowBinding_recordMetadata_emit)
  rw [expectedAtArrowRecordEncoded_bytes] at h
  simpa using h

/-- Decoding the exact one-column three-row nullable Int64 record body used by
the fixture's first Arrow TIMESTAMP batch returns the original ordered nullable
UTC-nanosecond observation slots. -/
theorem expectedAtArrowBinding_recordBody_decode :
    let body :=
      KBytes.ofChunks 1 1 [5] ++
        (KBytes.zeros 7 ++ KBytes.ofChunks 1 24
          [255, 255, 255, 255, 255, 255, 255, 255,
            0, 0, 0, 0, 0, 0, 0, 0,
            21, 205, 133, 61, 254, 156, 151, 23])
    TimestampBatch.decodeBatch {} expectedAtArrowBinding
      ⟨.recordBatch ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩, body.len⟩
      (body.slice 0 body.len) =
      .ok expectedAtArrowSlots := by
  set_option maxRecDepth 8192 in
  rfl

/-- The exact first RecordBatch frame bytes targeted by the UTC-nanosecond
fixture are accepted by `TimestampStream.readBatch {}` and consume the whole
frame, returning the precise nullable slots of the fixture's first Arrow
observation batch. This is the reader-side exact-byte prerequisite for the
remaining writer-emission bridge. -/
theorem expectedAtArrowBinding_firstRecordFrame_readBatch :
    let metadata :=
      KBytes.ofChunks 1 152
        [24, 0, 0, 0, 12, 0, 24, 0, 4, 0, 6, 0, 8, 0, 16, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 4, 0, 3, 0,
          32, 0, 0, 0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0,
          10, 0, 24, 0, 8, 0, 16, 0, 20, 0, 0, 0, 0, 0, 0, 0,
          16, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0,
          12, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
          3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          1, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0,
          24, 0, 0, 0, 0, 0, 0, 0]
    let body :=
      KBytes.ofChunks 1 1 [5] ++
        (KBytes.zeros 7 ++ KBytes.ofChunks 1 24
          [255, 255, 255, 255, 255, 255, 255, 255,
            0, 0, 0, 0, 0, 0, 0, 0,
            21, 205, 133, 61, 254, 156, 151, 23])
    let frame := StreamWriter.envelopeBytes metadata.len ++ (metadata ++ body)
    TimestampStream.readBatch {} frame expectedAtArrowBinding 0 metadata.len =
      .ok ⟨expectedAtArrowSlots, frame.len⟩ := by
  apply (TimestampStream.readBatch_iff {} expectedAtArrowRecordFrame expectedAtArrowBinding 0
    expectedAtArrowRecordMetadata.len expectedAtArrowSlots expectedAtArrowRecordFrame.len).2
  refine ⟨⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩, expectedAtArrowRecordBody.len,
    expectedAtArrowRecordBody.slice 0 expectedAtArrowRecordBody.len, ?_, ?_, ?_, ?_⟩
  · unfold expectedAtArrowRecordFrame
    rw [StreamWriter.metadataWindow (metadata := expectedAtArrowRecordMetadata)
      (body := expectedAtArrowRecordBody) (positive := by decide)]
    exact Formats.Arrow.readMessage_threeRowOneNullInt64Record_fullSlice
  · apply (Formats.Arrow.readBody_iff {} expectedAtArrowRecordFrame
      (8 + expectedAtArrowRecordMetadata.len) expectedAtArrowRecordBody.len
      (expectedAtArrowRecordBody.slice 0 expectedAtArrowRecordBody.len)).2
    refine ⟨by decide, ?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · unfold expectedAtArrowRecordFrame
      change 8 + expectedAtArrowRecordMetadata.len + expectedAtArrowRecordBody.len ≤
        8 + (expectedAtArrowRecordMetadata.len + expectedAtArrowRecordBody.len)
      exact Nat.le_refl _
    · unfold expectedAtArrowRecordFrame
      rw [StreamWriter.bodyWindow (metadata := expectedAtArrowRecordMetadata)
        (body := expectedAtArrowRecordBody) (positive := by decide)]
  · simpa [expectedAtArrowRecordBody] using expectedAtArrowBinding_recordBody_decode
  · unfold expectedAtArrowRecordFrame
    rfl

private def expectedAtArrowEmitRecordPayload : KBytes :=
  Writer.emitWords 1
    [255, 255, 255, 255, 255, 255, 255, 255,
      0, 0, 0, 0, 0, 0, 0, 0,
      21, 205, 133, 61, 254, 156, 151, 23]

private def expectedAtArrowEmitRecordBody : KBytes :=
  (Writer.packBuffers 0 [Writer.emitBitmap expectedAtArrowSlots, expectedAtArrowEmitRecordPayload]).2

private def expectedAtArrowEmitRecordMetadata : KBytes :=
  MetadataWriter.Wire.batchBytes ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩ 32

private def expectedAtArrowEmitRecordFrame : KBytes :=
  StreamWriter.envelopeBytes expectedAtArrowEmitRecordMetadata.len ++
    (expectedAtArrowEmitRecordMetadata ++ expectedAtArrowEmitRecordBody)

private theorem expectedAtArrowEmitRecordFrame_len :
    expectedAtArrowEmitRecordFrame.len =
      8 + expectedAtArrowEmitRecordMetadata.len + expectedAtArrowEmitRecordBody.len := by
  decide +kernel

private theorem expectedAtArrowBinding_recordBody_actual_equiv :
    expectedAtArrowRecordBody.slice 0 expectedAtArrowRecordBody.len ≈
      expectedAtArrowEmitRecordBody.slice 0 expectedAtArrowEmitRecordBody.len := by
  apply (KBytes.toByteArray_eq_iff).mp
  decide +kernel

/-- Decoding the packed body assembled by the actual first-record writer path
returns the same nullable UTC-nanosecond fixture slots as the earlier literal
body witness, without proving raw `KBytes` equality of the two trees. -/
theorem expectedAtArrowBinding_emitRecordBody_decode :
    let payload := Writer.emitWords 1
      [255, 255, 255, 255, 255, 255, 255, 255,
        0, 0, 0, 0, 0, 0, 0, 0,
        21, 205, 133, 61, 254, 156, 151, 23]
    let (_buffers, body) := Writer.packBuffers 0 [Writer.emitBitmap expectedAtArrowSlots, payload]
    TimestampBatch.decodeBatch {} expectedAtArrowBinding
      ⟨.recordBatch ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩, body.len⟩
      (body.slice 0 body.len) =
      .ok expectedAtArrowSlots := by
  change TimestampBatch.decodeBatch {} expectedAtArrowBinding
    ⟨.recordBatch ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩, expectedAtArrowEmitRecordBody.len⟩
    (expectedAtArrowEmitRecordBody.slice 0 expectedAtArrowEmitRecordBody.len) =
    .ok expectedAtArrowSlots
  have hlen : expectedAtArrowEmitRecordBody.len = expectedAtArrowRecordBody.len := by
    decide +kernel
  have hliteral :
      TimestampBatch.decodeBatch {} expectedAtArrowBinding
        ⟨.recordBatch ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩, expectedAtArrowEmitRecordBody.len⟩
        (expectedAtArrowRecordBody.slice 0 expectedAtArrowEmitRecordBody.len) =
        .ok expectedAtArrowSlots := by
    simpa [expectedAtArrowRecordBody, hlen] using expectedAtArrowBinding_recordBody_decode
  have hsame :
      expectedAtArrowRecordBody.slice 0 expectedAtArrowEmitRecordBody.len ≈
        expectedAtArrowEmitRecordBody.slice 0 expectedAtArrowEmitRecordBody.len := by
    simpa [hlen] using expectedAtArrowBinding_recordBody_actual_equiv
  exact TimestampBatch.decodeBatch_congr (wfLeft := by rw [hlen]; decide)
    (wfRight := by
      have hbodyWf : expectedAtArrowEmitRecordBody.wf = true := by decide +kernel
      have hbound : 0 + expectedAtArrowEmitRecordBody.len ≤ expectedAtArrowEmitRecordBody.len := by simp
      exact KBytes.wf_slice expectedAtArrowEmitRecordBody 0 expectedAtArrowEmitRecordBody.len hbodyWf hbound)
    hsame hliteral

/-- The exact first RecordBatch frame assembled by the actual UTC-nanosecond
writer path is accepted by `TimestampStream.readBatch {}` and consumes the
whole frame, returning the precise nullable slots of the fixture's first Arrow
observation batch. This closes the actual-frame reader bridge while still
leaving whole-stream EOS/suffix composition to a later slice. -/
theorem expectedAtArrowBinding_emitRecord_readBatch :
    let payload := Writer.emitWords 1
      [255, 255, 255, 255, 255, 255, 255, 255,
        0, 0, 0, 0, 0, 0, 0, 0,
        21, 205, 133, 61, 254, 156, 151, 23]
    let (_buffers, body) := Writer.packBuffers 0 [Writer.emitBitmap expectedAtArrowSlots, payload]
    let metadata := MetadataWriter.Wire.batchBytes ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩ 32
    let frame := StreamWriter.envelopeBytes metadata.len ++ (metadata ++ body)
    TimestampStream.readBatch {} frame expectedAtArrowBinding 0 metadata.len =
      .ok ⟨expectedAtArrowSlots, frame.len⟩ := by
  change TimestampStream.readBatch {} expectedAtArrowEmitRecordFrame expectedAtArrowBinding 0
    expectedAtArrowEmitRecordMetadata.len =
    .ok ⟨expectedAtArrowSlots, expectedAtArrowEmitRecordFrame.len⟩
  have hbodyLen : expectedAtArrowEmitRecordBody.len = 32 := by
    decide +kernel
  have hbodyAligned : expectedAtArrowEmitRecordBody.len % 8 = 0 := by
    simp [hbodyLen]
  have hbodyBudget : expectedAtArrowEmitRecordBody.len ≤ ({} : Limits).bodyBytes := by
    simp [hbodyLen]
  apply (TimestampStream.readBatch_iff {} expectedAtArrowEmitRecordFrame expectedAtArrowBinding 0
    expectedAtArrowEmitRecordMetadata.len expectedAtArrowSlots expectedAtArrowEmitRecordFrame.len).2
  refine ⟨⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩, expectedAtArrowEmitRecordBody.len,
    expectedAtArrowEmitRecordBody.slice 0 expectedAtArrowEmitRecordBody.len, ?_, ?_, ?_, ?_⟩
  · unfold expectedAtArrowEmitRecordFrame expectedAtArrowEmitRecordMetadata
    rw [StreamWriter.metadataWindow (metadata := MetadataWriter.Wire.batchBytes ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩ 32)
      (body := expectedAtArrowEmitRecordBody) (positive := by decide)]
    rw [hbodyLen]
    exact Formats.Arrow.readMessage_flatWriterThreeRowOneNullInt64Record_fullSlice
  · apply (Formats.Arrow.readBody_iff {} expectedAtArrowEmitRecordFrame
      (8 + expectedAtArrowEmitRecordMetadata.len) expectedAtArrowEmitRecordBody.len
      (expectedAtArrowEmitRecordBody.slice 0 expectedAtArrowEmitRecordBody.len)).2
    refine ⟨by decide, hbodyAligned, hbodyBudget, ?_, ?_⟩
    · rw [expectedAtArrowEmitRecordFrame_len]
    · unfold expectedAtArrowEmitRecordFrame
      rw [StreamWriter.bodyWindow (metadata := expectedAtArrowEmitRecordMetadata)
        (body := expectedAtArrowEmitRecordBody) (positive := by decide)]
  · exact expectedAtArrowBinding_emitRecordBody_decode
  · rw [expectedAtArrowEmitRecordFrame_len]

private def expectedAtArrowEmitSchemaFrame : KBytes :=
  StreamWriter.envelopeBytes (TimestampStream.Writer.Internal.schemaSize expectedAtArrowBinding) ++
    TimestampStream.Writer.Internal.schemaMetadata expectedAtArrowBinding

private def expectedAtArrowEmitStream : KBytes :=
  expectedAtArrowEmitSchemaFrame ++ (expectedAtArrowEmitRecordFrame ++ StreamWriter.eos)

private theorem expectedAtArrowEmitSchemaFrame_len :
    expectedAtArrowEmitSchemaFrame.len =
      8 + TimestampStream.Writer.Internal.schemaSize expectedAtArrowBinding := by
  unfold expectedAtArrowEmitSchemaFrame
  change (StreamWriter.envelopeBytes (TimestampStream.Writer.Internal.schemaSize expectedAtArrowBinding)).len +
      (TimestampStream.Writer.Internal.schemaMetadata expectedAtArrowBinding).len =
    8 + TimestampStream.Writer.Internal.schemaSize expectedAtArrowBinding
  rw [TimestampStream.Writer.schemaMetadata_size expectedAtArrowBinding]
  rfl

private theorem expectedAtArrowEmitSchemaFrame_aligned :
    expectedAtArrowEmitSchemaFrame.len % 8 = 0 := by
  rw [expectedAtArrowEmitSchemaFrame_len]
  decide

private theorem expectedAtArrowEmitRecordMetadata_len :
    expectedAtArrowEmitRecordMetadata.len = 152 := by
  decide +kernel

private theorem expectedAtArrowEmitRecordBody_len :
    expectedAtArrowEmitRecordBody.len = 32 := by
  decide +kernel

private theorem expectedAtArrowEmitRecordFrame_aligned :
    expectedAtArrowEmitRecordFrame.len % 8 = 0 := by
  rw [expectedAtArrowEmitRecordFrame_len, expectedAtArrowEmitRecordMetadata_len,
    expectedAtArrowEmitRecordBody_len]
  decide

private theorem expectedAtArrowEmitRecordFrame_wf :
    expectedAtArrowEmitRecordFrame.wf = true := by
  decide +kernel

private theorem expectedAtArrowEmitRecordFrame_readEnvelope :
    readEnvelope {} expectedAtArrowEmitRecordFrame 0 =
      .ok (.metadata expectedAtArrowEmitRecordMetadata.len) := by
  unfold expectedAtArrowEmitRecordFrame
  refine StreamWriter.readEnvelope_of_metadata (positive := by decide) (signed := by decide)
    (aligned := by rw [expectedAtArrowEmitRecordMetadata_len]; decide)
    (budget := by rw [expectedAtArrowEmitRecordMetadata_len]; decide) ?_
  rw [expectedAtArrowEmitRecordMetadata_len, expectedAtArrowEmitRecordBody_len]
  decide

private theorem expectedAtArrowEmitSchemaFrame_wf :
    expectedAtArrowEmitSchemaFrame.wf = true := by
  decide +kernel

private theorem expectedAtArrowEmitStream_wf : expectedAtArrowEmitStream.wf = true := by
  decide +kernel

private theorem expectedAtArrowBinding_emitSchema_actual :
    TimestampStream.Writer.emitSchema {} expectedAtArrowBinding =
      .ok expectedAtArrowEmitSchemaFrame := by
  simpa [expectedAtArrowEmitSchemaFrame] using expectedAtArrowBinding_emitSchema

private theorem expectedAtArrowBinding_emitRecord_actual :
    TimestampBatch.Writer.emitRecord {} expectedAtArrowBinding expectedAtArrowSlots =
      .ok expectedAtArrowEmitRecordFrame := by
  simpa [expectedAtArrowEmitRecordFrame, expectedAtArrowEmitRecordMetadata,
    expectedAtArrowEmitRecordBody, expectedAtArrowEmitRecordPayload] using
      expectedAtArrowBinding_emitRecord

/-- The unchecked one-batch TIMESTAMP stream serializer for the fixture emits
exactly the certified Schema frame, the actual first RecordBatch frame, and the
standard Arrow IPC EOS marker. -/
theorem expectedAtArrowBinding_serialize :
    let schema :=
      StreamWriter.envelopeBytes (TimestampStream.Writer.Internal.schemaSize expectedAtArrowBinding) ++
        TimestampStream.Writer.Internal.schemaMetadata expectedAtArrowBinding
    let payload := Writer.emitWords 1
      [255, 255, 255, 255, 255, 255, 255, 255,
        0, 0, 0, 0, 0, 0, 0, 0,
        21, 205, 133, 61, 254, 156, 151, 23]
    let (_buffers, body) := Writer.packBuffers 0 [Writer.emitBitmap expectedAtArrowSlots, payload]
    let metadata := MetadataWriter.Wire.batchBytes ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩ 32
    TimestampStream.Writer.Internal.serialize {} expectedAtArrowBinding [expectedAtArrowSlots] =
      .ok (schema ++
        ((StreamWriter.envelopeBytes metadata.len ++ (metadata ++ body)) ++ StreamWriter.eos)) := by
  change TimestampStream.Writer.Internal.serialize {} expectedAtArrowBinding [expectedAtArrowSlots] =
    .ok expectedAtArrowEmitStream
  unfold TimestampStream.Writer.Internal.serialize
  simp [Body.checkBudget, Bind.bind, Except.bind, Except.mapError, Pure.pure, Except.pure]
  rw [expectedAtArrowBinding_emitSchema_actual]
  simp [Bind.bind, Except.bind, Pure.pure, Except.pure]
  unfold TimestampStream.Writer.Internal.emitRecord
  rw [expectedAtArrowBinding_emitRecord_actual]
  simp [expectedAtArrowEmitStream, Bind.bind, Except.bind, Except.mapError, Pure.pure, Except.pure]

/-- Starting at the exact cursor returned by the emitted Schema frame, the
fixture's actual one-batch TIMESTAMP stream suffix consists of that admitted
first RecordBatch followed by exact EOS at the final cursor. -/
theorem expectedAtArrowBinding_emitStream_batchesWire :
    let schema :=
      StreamWriter.envelopeBytes (TimestampStream.Writer.Internal.schemaSize expectedAtArrowBinding) ++
        TimestampStream.Writer.Internal.schemaMetadata expectedAtArrowBinding
    let payload := Writer.emitWords 1
      [255, 255, 255, 255, 255, 255, 255, 255,
        0, 0, 0, 0, 0, 0, 0, 0,
        21, 205, 133, 61, 254, 156, 151, 23]
    let (_buffers, body) := Writer.packBuffers 0 [Writer.emitBitmap expectedAtArrowSlots, payload]
    let metadata := MetadataWriter.Wire.batchBytes ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩ 32
    let record := StreamWriter.envelopeBytes metadata.len ++ (metadata ++ body)
    let wire := schema ++ (record ++ StreamWriter.eos)
    TimestampStream.BatchesWire {} wire expectedAtArrowBinding ({} : Limits).batches schema.len
      [expectedAtArrowSlots] := by
  change TimestampStream.BatchesWire {} expectedAtArrowEmitStream expectedAtArrowBinding 4096
    expectedAtArrowEmitSchemaFrame.len [expectedAtArrowSlots]
  let recordWindow :
      StreamWriter.Window expectedAtArrowEmitRecordFrame expectedAtArrowEmitStream
        expectedAtArrowEmitSchemaFrame.len :=
    .right expectedAtArrowEmitSchemaFrame (.left .self StreamWriter.eos)
  have hrecordEnvelope :
      readEnvelope {} expectedAtArrowEmitStream expectedAtArrowEmitSchemaFrame.len =
        .ok (.metadata expectedAtArrowEmitRecordMetadata.len) := by
    exact StreamWriter.Window.readEnvelope_at recordWindow expectedAtArrowEmitSchemaFrame_aligned
      expectedAtArrowEmitRecordFrame_wf expectedAtArrowEmitRecordFrame_readEnvelope
  have hrecordLocal :
      TimestampStream.readBatch {} expectedAtArrowEmitRecordFrame expectedAtArrowBinding 0
        expectedAtArrowEmitRecordMetadata.len =
        .ok ⟨expectedAtArrowSlots, expectedAtArrowEmitRecordFrame.len⟩ := by
    simpa [expectedAtArrowEmitRecordFrame, expectedAtArrowEmitRecordMetadata,
      expectedAtArrowEmitRecordBody, expectedAtArrowEmitRecordPayload] using
        expectedAtArrowBinding_emitRecord_readBatch
  obtain ⟨batch, length, body, hmessage, hbody, hdecode, hnext⟩ :=
    (TimestampStream.readBatch_iff {} expectedAtArrowEmitRecordFrame expectedAtArrowBinding 0
      expectedAtArrowEmitRecordMetadata.len expectedAtArrowSlots expectedAtArrowEmitRecordFrame.len).1
      hrecordLocal
  have hwholeBatch :
      TimestampStream.readBatch {} expectedAtArrowEmitStream expectedAtArrowBinding
        expectedAtArrowEmitSchemaFrame.len expectedAtArrowEmitRecordMetadata.len =
        .ok ⟨expectedAtArrowSlots,
          expectedAtArrowEmitSchemaFrame.len + expectedAtArrowEmitRecordFrame.len⟩ := by
    apply (TimestampStream.readBatch_iff {} expectedAtArrowEmitStream expectedAtArrowBinding
      expectedAtArrowEmitSchemaFrame.len expectedAtArrowEmitRecordMetadata.len expectedAtArrowSlots
      (expectedAtArrowEmitSchemaFrame.len + expectedAtArrowEmitRecordFrame.len)).2
    refine ⟨batch, length, body, ?_, ?_, hdecode, ?_⟩
    · rw [StreamWriter.Window.slice recordWindow 8 expectedAtArrowEmitRecordMetadata.len
        (by rw [expectedAtArrowEmitRecordFrame_len]; omega)]
      exact hmessage
    · exact StreamWriter.Window.readBody_at recordWindow expectedAtArrowEmitSchemaFrame_aligned hbody
    · rw [hnext]
      omega
  let eosWindow :
      StreamWriter.Window StreamWriter.eos expectedAtArrowEmitStream
        (expectedAtArrowEmitSchemaFrame.len + expectedAtArrowEmitRecordFrame.len) :=
    .right expectedAtArrowEmitSchemaFrame (.right expectedAtArrowEmitRecordFrame .self)
  have heos :
      readEnvelope {} expectedAtArrowEmitStream
        (expectedAtArrowEmitSchemaFrame.len + expectedAtArrowEmitRecordFrame.len) = .ok .eos := by
    exact StreamWriter.Window.readEnvelope_at eosWindow
      (by
        rw [expectedAtArrowEmitSchemaFrame_len, expectedAtArrowEmitRecordFrame_len,
          expectedAtArrowEmitRecordMetadata_len, expectedAtArrowEmitRecordBody_len]
        decide)
      (by decide +kernel) (StreamWriter.read_eos {})
  refine TimestampStream.BatchesWire.next hrecordEnvelope hwholeBatch ?_
  refine TimestampStream.BatchesWire.eos heos ?_
  have hlen : expectedAtArrowEmitStream.len =
      expectedAtArrowEmitSchemaFrame.len + (expectedAtArrowEmitRecordFrame.len + 8) := by
    rfl
  omega

/-- Reading batches from the exact schema cursor on the actual emitted stream
recovers the fixture's one ordered nullable TIMESTAMP batch and then stops at
that stream's exact EOS suffix. -/
theorem expectedAtArrowBinding_emitStream_readBatches :
    let schema :=
      StreamWriter.envelopeBytes (TimestampStream.Writer.Internal.schemaSize expectedAtArrowBinding) ++
        TimestampStream.Writer.Internal.schemaMetadata expectedAtArrowBinding
    let payload := Writer.emitWords 1
      [255, 255, 255, 255, 255, 255, 255, 255,
        0, 0, 0, 0, 0, 0, 0, 0,
        21, 205, 133, 61, 254, 156, 151, 23]
    let (_buffers, body) := Writer.packBuffers 0 [Writer.emitBitmap expectedAtArrowSlots, payload]
    let metadata := MetadataWriter.Wire.batchBytes ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩ 32
    let record := StreamWriter.envelopeBytes metadata.len ++ (metadata ++ body)
    let wire := schema ++ (record ++ StreamWriter.eos)
    TimestampStream.readBatches {} wire expectedAtArrowBinding ({} : Limits).batches 0 schema.len =
      .ok [expectedAtArrowSlots] := by
  change TimestampStream.readBatches {} expectedAtArrowEmitStream expectedAtArrowBinding 4096 0
    expectedAtArrowEmitSchemaFrame.len = .ok [expectedAtArrowSlots]
  simpa [expectedAtArrowEmitStream, expectedAtArrowEmitSchemaFrame,
    expectedAtArrowEmitRecordFrame, expectedAtArrowEmitRecordMetadata,
    expectedAtArrowEmitRecordBody, expectedAtArrowEmitRecordPayload] using
      (TimestampStream.readBatches_iff {} expectedAtArrowEmitStream expectedAtArrowBinding 4096 0
        expectedAtArrowEmitSchemaFrame.len [expectedAtArrowSlots]).2
        expectedAtArrowBinding_emitStream_batchesWire

/-- Reading the first Schema frame of the exact whole emitted UTC-nanosecond
stream succeeds at the same cursor as the standalone schema frame, even in the
presence of the trailing record frame and EOS suffix. -/
theorem expectedAtArrowBinding_emitStream_readSchema :
    let schema :=
      StreamWriter.envelopeBytes (TimestampStream.Writer.Internal.schemaSize expectedAtArrowBinding) ++
        TimestampStream.Writer.Internal.schemaMetadata expectedAtArrowBinding
    let payload := Writer.emitWords 1
      [255, 255, 255, 255, 255, 255, 255, 255,
        0, 0, 0, 0, 0, 0, 0, 0,
        21, 205, 133, 61, 254, 156, 151, 23]
    let (_buffers, body) := Writer.packBuffers 0 [Writer.emitBitmap expectedAtArrowSlots, payload]
    let metadata := MetadataWriter.Wire.batchBytes ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩ 32
    let record := StreamWriter.envelopeBytes metadata.len ++ (metadata ++ body)
    let wire := schema ++ (record ++ StreamWriter.eos)
    TimestampStream.readSchema {} wire = .ok ⟨expectedAtArrowBinding, schema.len⟩ := by
  rw [expectedAtArrowEmitSchemaFrame_len]
  apply (TimestampStream.readSchema_iff {} expectedAtArrowEmitStream expectedAtArrowBinding
    (8 + TimestampStream.Writer.Internal.schemaSize expectedAtArrowBinding)).2
  let schemaWindow :
      StreamWriter.Window expectedAtArrowEmitSchemaFrame expectedAtArrowEmitStream 0 :=
    .left .self (expectedAtArrowEmitRecordFrame ++ StreamWriter.eos)
  refine ⟨TimestampStream.Writer.Internal.schemaSize expectedAtArrowBinding,
    ⟨.little, [⟨"at", true, .timestamp .nanosecond (some "UTC")⟩]⟩, ?_, ?_, ?_, rfl⟩
  · have hschemaEnvelope :
        readEnvelope {} expectedAtArrowEmitSchemaFrame 0 =
          .ok (.metadata (TimestampStream.Writer.Internal.schemaSize expectedAtArrowBinding)) := by
      unfold expectedAtArrowEmitSchemaFrame
      refine StreamWriter.readEnvelope_of_metadata (positive := by decide) (signed := by decide)
        (aligned := by rw [TimestampStream.Writer.schemaMetadata_size expectedAtArrowBinding]; decide)
        (budget := by decide) ?_
      rw [TimestampStream.Writer.schemaMetadata_size expectedAtArrowBinding]
      exact Nat.le_refl _
    exact StreamWriter.Window.readEnvelope_at schemaWindow (by decide)
      expectedAtArrowEmitSchemaFrame_wf hschemaEnvelope
  · rw [StreamWriter.Window.slice schemaWindow 8
      (TimestampStream.Writer.Internal.schemaSize expectedAtArrowBinding)
      (by rw [expectedAtArrowEmitSchemaFrame_len]; omega)]
    simpa [expectedAtArrowEmitSchemaFrame] using expectedAtArrowBinding_schemaFrame_readMessage
  · rfl

/-- The exact whole emitted UTC-nanosecond stream for the fixture is accepted
by `TimestampStream.read {}` and recovers the same binding and one-batch
nullable slot list as the writer input. -/
theorem expectedAtArrowBinding_emitStream_read :
    let schema :=
      StreamWriter.envelopeBytes (TimestampStream.Writer.Internal.schemaSize expectedAtArrowBinding) ++
        TimestampStream.Writer.Internal.schemaMetadata expectedAtArrowBinding
    let payload := Writer.emitWords 1
      [255, 255, 255, 255, 255, 255, 255, 255,
        0, 0, 0, 0, 0, 0, 0, 0,
        21, 205, 133, 61, 254, 156, 151, 23]
    let (_buffers, body) := Writer.packBuffers 0 [Writer.emitBitmap expectedAtArrowSlots, payload]
    let metadata := MetadataWriter.Wire.batchBytes ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩ 32
    let record := StreamWriter.envelopeBytes metadata.len ++ (metadata ++ body)
    let wire := schema ++ (record ++ StreamWriter.eos)
    TimestampStream.read {} wire = .ok ⟨expectedAtArrowBinding, [expectedAtArrowSlots]⟩ := by
  change TimestampStream.read {} expectedAtArrowEmitStream =
    .ok ⟨expectedAtArrowBinding, [expectedAtArrowSlots]⟩
  apply (TimestampStream.read_iff {} expectedAtArrowEmitStream
    ⟨expectedAtArrowBinding, [expectedAtArrowSlots]⟩).2
  refine ⟨expectedAtArrowEmitStream_wf, expectedAtArrowEmitSchemaFrame.len, ?_, ?_⟩
  · have hschema :
        TimestampStream.readSchema {} expectedAtArrowEmitStream =
          .ok ⟨expectedAtArrowBinding, expectedAtArrowEmitSchemaFrame.len⟩ := by
      simpa [expectedAtArrowEmitStream, expectedAtArrowEmitSchemaFrame,
        expectedAtArrowEmitRecordFrame, expectedAtArrowEmitRecordMetadata,
        expectedAtArrowEmitRecordBody, expectedAtArrowEmitRecordPayload] using
          expectedAtArrowBinding_emitStream_readSchema
    exact hschema
  · simpa [expectedAtArrowEmitStream, expectedAtArrowEmitSchemaFrame,
      expectedAtArrowEmitRecordFrame, expectedAtArrowEmitRecordMetadata,
      expectedAtArrowEmitRecordBody, expectedAtArrowEmitRecordPayload] using
        expectedAtArrowBinding_emitStream_batchesWire

/-- The checked one-batch TIMESTAMP stream writer gate succeeds on the fixture
from the exact serializer result and exact whole-stream readback facts, without
assuming writer success up front. -/
theorem expectedAtArrowBinding_emit :
    let schema :=
      StreamWriter.envelopeBytes (TimestampStream.Writer.Internal.schemaSize expectedAtArrowBinding) ++
        TimestampStream.Writer.Internal.schemaMetadata expectedAtArrowBinding
    let payload := Writer.emitWords 1
      [255, 255, 255, 255, 255, 255, 255, 255,
        0, 0, 0, 0, 0, 0, 0, 0,
        21, 205, 133, 61, 254, 156, 151, 23]
    let (_buffers, body) := Writer.packBuffers 0 [Writer.emitBitmap expectedAtArrowSlots, payload]
    let metadata := MetadataWriter.Wire.batchBytes ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩ 32
    TimestampStream.Writer.emit {} expectedAtArrowBinding [expectedAtArrowSlots] =
      .ok (schema ++
        ((StreamWriter.envelopeBytes metadata.len ++ (metadata ++ body)) ++ StreamWriter.eos)) := by
  change TimestampStream.Writer.emit {} expectedAtArrowBinding [expectedAtArrowSlots] =
    .ok expectedAtArrowEmitStream
  have hserialize :
      TimestampStream.Writer.Internal.serialize {} expectedAtArrowBinding [expectedAtArrowSlots] =
        .ok expectedAtArrowEmitStream := by
    simpa [expectedAtArrowEmitStream, expectedAtArrowEmitSchemaFrame,
      expectedAtArrowEmitRecordFrame, expectedAtArrowEmitRecordMetadata,
      expectedAtArrowEmitRecordBody, expectedAtArrowEmitRecordPayload] using
        expectedAtArrowBinding_serialize
  have hreadback :
      TimestampStream.read {} expectedAtArrowEmitStream =
        .ok ⟨expectedAtArrowBinding, [expectedAtArrowSlots]⟩ := by
    exact expectedAtArrowBinding_emitStream_read
  exact TimestampStream.Writer.emit_of_serialize_of_readback hserialize hreadback

def readAsExpected : Except ProfileError (List PhysicalColumn) → Bool
  | .ok observation => decide (observation = expected)
  | .error _ => false

theorem fixture_read : readAsExpected (readFile fixtureFraming) = true := by
  decide +kernel

private theorem fixture_read_eq : readFile fixtureFraming = .ok expected := by
  have h := fixture_read
  cases read : readFile fixtureFraming with
  | ok observation =>
      simp only [readAsExpected, read, decide_eq_true_eq] at h
      cases h
      exact read
  | error error =>
      simp [readAsExpected, read] at h

/-- The mixed physical reader exposes the first temporal timestamp column as a
typed nullable instant observation without changing the shared lattice carrier. -/
theorem fixture_at_observed :
    (match readFile fixtureFraming with
    | .ok columns => TimeSeriesTimestamp.FeatherV1.observeTimestampColumnAt .utcOnly 0 columns
    | .error _ => .error (.missingColumn 0)) = .ok expectedAtObserved := by
  rw [fixture_read_eq]
  rfl

/-- Running the direct adapter on the fixture's selected timestamp observation
recovers the exact nullable Arrow writer input used by the stream emitter. -/
theorem fixture_at_toArrowObservation :
    (match readFile fixtureFraming with
    | .ok columns => TimeSeriesTimestamp.FeatherV1.observeTimestampColumnAtToArrowObservation
        .utcOnly 0 columns
    | .error _ => .error (.observe (.missingColumn 0))) = .ok expectedAtArrowObservation := by
  rw [fixture_read_eq]
  rfl

/-- The fixture's exact physical columns, in metadata order: the temporal
metadata (unit and timezone as stored) and the raw stored integers. -/
theorem fixture_wire : ∃ table cells, Wire fixtureFraming table cells expected := by
  have h := fixture_read
  unfold readAsExpected at h
  split at h
  · rename_i observation read
    simp only [decide_eq_true_eq] at h
    rw [← h]
    exact readFile_sound read
  · exact absurd h Bool.false_ne_true

/-- On the existing temporal fixture, every successful supported wrapper
emission reads back as the exact nullable UTC nanosecond batch for the first
selected timestamp column. This remains success-only: the closed executable
admission check for this concrete fixture is not restated here. -/
theorem fixture_at_toArrowIpc_readback {arrowWire : KBytes}
    (h : TimeSeriesTimestamp.FeatherV1.emitTimestampColumnAtToArrowIpc {}
      .utcOnly 0 fixtureFraming = .ok arrowWire) :
    Formats.Arrow.TimestampStream.read {} arrowWire =
      .ok ⟨expectedAtArrowBinding, [expectedAtArrowSlots]⟩ := by
  obtain ⟨table, cells, wire⟩ := fixture_wire
  obtain ⟨arrowObservation, tz, hreadback, hadapt, observed, hobs, hname, hnullable,
    hmd, htz, hcells⟩ :=
    TimeSeriesTimestamp.FeatherV1.emitTimestampColumnAtToArrowIpc_readback wire h
  have hfixtureAdapt :
      TimeSeriesTimestamp.FeatherV1.observeTimestampColumnAtToArrowObservation
        .utcOnly 0 expected = .ok expectedAtArrowObservation := by
    simpa [fixture_read_eq] using fixture_at_toArrowObservation
  rw [hfixtureAdapt] at hadapt
  injection hadapt with harrow
  cases harrow
  simpa [expectedAtArrowObservation] using hreadback

/-- Instantiating the cross-format agreement theorem on the fixture yields the
same policy split as the public statement: either the checked Arrow metadata is
accepted and Feather returns the Arrow-observed instants, or the same metadata
rejection is surfaced on the Feather side. -/
theorem fixture_arrow_slots_agreement :
    match TimeSeriesTimestamp.Arrow.checkInstantMetadata .utcOnly expectedAtArrowBinding.metadata with
    | .ok _ =>
        (match readFile fixtureFraming with
        | .ok columns => TimeSeriesTimestamp.FeatherV1.observeTimestampColumnAt .utcOnly 0 columns
        | .error _ => .error (.missingColumn 0)) =
          .ok ⟨"at", .timestamp 3 "UTC",
            expectedAtArrowSlots.map
              (Option.map fun ticks => (⟨ticks.denote.ticks⟩ : TimeSeriesTimestamp.Instant))⟩
    | .error err =>
        (match readFile fixtureFraming with
        | .ok columns => TimeSeriesTimestamp.FeatherV1.observeTimestampColumnAt .utcOnly 0 columns
        | .error _ => .error (.missingColumn 0)) =
          .error (.column 0 (.metadata err)) := by
  rcases fixture_wire with ⟨table, cells, wire⟩
  exact
    (TimeSeriesTimestamp.FeatherV1.observeTimestampColumnAt_readFile_agrees_with_arrowSlots
      (framing := fixtureFraming) (policy := .utcOnly) (index := 0)
      (table := table) (cells := cells) (observation := expected)
      (name := "at") (temporal := .timestamp 3 "UTC")
      (rawCells := [some (.int64 (-1)), none, some (.int64 1700000000123456789)])
      (binding := expectedAtArrowBinding) (slots := expectedAtArrowSlots)
      wire rfl rfl
      (by
        constructor
        · rfl
        · constructor
          · trivial
          · constructor
            · rfl
            · constructor))

/-- Semantic agreement only: the fixture's first Feather V1 timestamp column and
one checked Arrow timestamp observation with the same lifted metadata and ordered
nullable signed ticks produce the same ordered nullable `Instant`s. This is not a
verified Feather ↔ Arrow byte transcoder. -/
theorem fixture_at_observed_agrees_with_arrow_slots :
    (match readFile fixtureFraming with
    | .ok columns => TimeSeriesTimestamp.FeatherV1.observeTimestampColumnAt .utcOnly 0 columns
    | .error _ => .error (.missingColumn 0)) = .ok expectedAtObserved := by
  exact fixture_at_observed

/-- The CATEGORY profile reads the same temporal metadata, and then rejects
the first column: it admits no temporal column. -/
theorem category_rejects_temporal :
    (match Category.readFile fixtureFraming with
      | .error (.temporal 0) => true
      | _ => false) = true := by
  decide +kernel

end Silmaril.Formats.Feather.V1.Physical.TemporalExamples
