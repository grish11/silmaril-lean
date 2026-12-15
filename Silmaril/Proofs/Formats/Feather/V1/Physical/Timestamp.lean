module

public import Silmaril.Formats.TimeSeriesTimestamp.Defs
import Silmaril.Formats.TimeSeriesTimestamp.Thms
import Silmaril.Formats.Arrow.TimestampStream.Writer.Thms
import Silmaril.Formats.Feather.V1.Physical.Thms

public section

namespace Silmaril.Proofs.Formats.Feather.V1.Physical.Timestamp

open Silmaril.Formats Silmaril.Formats.Arrow Silmaril.Formats.Feather.V1
open Silmaril.Formats.Feather.V1.Physical
open Silmaril.Numeric.Timestamp (TickUnit)
open Silmaril.Formats.TimeSeriesTimestamp (TimezonePolicy)

theorem adapt_utc {columns : List PhysicalColumn} {index : Nat} {xs : List (Option Int64)}
    (policy : TimezonePolicy) {name : String} {code : Nat} {unit : TickUnit}
    (units : TimeSeriesTimestamp.FeatherV1.tickUnit? code = some unit)
    (selected : columns[index]? = some ⟨name, .int64, .temporal (.timestamp code "UTC")
      (xs.map (Option.map Fixed.Scalar.int64))⟩) :
    let b : TimestampBatch.Binding := ⟨name, true, TimeSeriesTimestamp.Arrow.utc unit⟩
    TimeSeriesTimestamp.FeatherV1.observeTimestampColumnAtToArrowObservation policy index columns =
      .ok ⟨b, xs.map (Option.map b.metadata.decode)⟩ := by
  let b : TimestampBatch.Binding := ⟨name, true, TimeSeriesTimestamp.Arrow.utc unit⟩
  let instant (n : Int64) := (Numeric.Timestamp.Ticks.ofInt64 .utcInstant unit n).denote
  have decodeOk : TimeSeriesTimestamp.Arrow.checkInstantMetadata policy ⟨unit, some "UTC"⟩ =
      .ok "UTC" := by cases policy <;> rfl
  have encodeOk : TimeSeriesTimestamp.Arrow.checkEncodeMetadata policy ⟨unit, some "UTC"⟩ =
      .ok "UTC" := by cases policy <;> rfl
  have roundtrip (n : Int64) :
      TimeSeriesTimestamp.Arrow.encodeInt64 policy b.metadata (instant n) =
        .ok n :=
    TimeSeriesTimestamp.Arrow.encodeInt64_eq_ok_iff.mpr ⟨⟨"UTC", decodeOk⟩, rfl⟩
  have observe (raw : List (Option Int64)) (i : Nat) :
      TimeSeriesTimestamp.FeatherV1.observeTimestampCells unit i
        (raw.map (Option.map Fixed.Scalar.int64)) = .ok (raw.map (Option.map instant)) := by
    induction raw generalizing i with
    | nil => rfl
    | cons head tail ih =>
      cases head <;> simp [TimeSeriesTimestamp.FeatherV1.observeTimestampCells, ih, instant]
  have encode (raw : List (Option Int64)) (i : Nat) :
      TimeSeriesTimestamp.FeatherV1.toArrowSlots policy b i
        (raw.map (Option.map instant)) =
        .ok (raw.map (Option.map b.metadata.decode)) := by
    induction raw generalizing i with
    | nil => rfl
    | cons head tail ih =>
      cases head <;> simp [TimeSeriesTimestamp.FeatherV1.toArrowSlots, ih, roundtrip,
        Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
  have observed : TimeSeriesTimestamp.FeatherV1.observeTimestampColumnAt policy index columns =
      .ok ⟨name, .timestamp code "UTC", xs.map (Option.map instant)⟩ := by
    simp [TimeSeriesTimestamp.FeatherV1.observeTimestampColumnAt, selected,
      TimeSeriesTimestamp.FeatherV1.observeTimestampColumn, TimeSeriesTimestamp.FeatherV1.toArrowMetadata,
      units, decodeOk, observe, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
  simp only [b, TimeSeriesTimestamp.Arrow.utc] at encode
  simp [TimeSeriesTimestamp.FeatherV1.observeTimestampColumnAtToArrowObservation, observed,
    TimeSeriesTimestamp.FeatherV1.toArrowObservation, TimeSeriesTimestamp.FeatherV1.toEncodeArrowMetadata,
    units, encodeOk, TimeSeriesTimestamp.Arrow.utc, encode, Except.mapError, Bind.bind, Except.bind,
    Pure.pure, Except.pure]

theorem wire_utc_toArrowIpc {input : KBytes} {framing : LegacyFraming input}
    {table : Table} {cells : List Cells} {columns : List PhysicalColumn}
    {index : Nat} {xs : List (Option Int64)}
    (wire : Wire framing table cells columns)
    (policy : TimezonePolicy) {name : String} {code : Nat} {unit : TickUnit}
    (units : TimeSeriesTimestamp.FeatherV1.tickUnit? code = some unit)
    (cap : 133 + name.utf8ByteSize ≤ ({} : Limits).metadataBytes)
    (rows : xs.length ≤ ({} : Limits).rows)
    (selected : columns[index]? = some ⟨name, .int64, .temporal (.timestamp code "UTC")
      (xs.map (Option.map Fixed.Scalar.int64))⟩) :
    let b : TimestampBatch.Binding := ⟨name, true, TimeSeriesTimestamp.Arrow.utc unit⟩
    let slots := xs.map (Option.map b.metadata.decode)
    ∃ ipc : KBytes,
      ipc.len = 256 + TimestampStream.Writer.Internal.nameFragmentSize name +
        8 * ((xs.length + 63) / 64 + xs.length) ∧
      TimeSeriesTimestamp.FeatherV1.emitTimestampColumnAtToArrowIpc {} policy index framing = .ok ipc ∧
      TimestampStream.Writer.emit {} b [slots] = .ok ipc ∧
      TimestampStream.read {} ipc = .ok ⟨b, [slots]⟩ := by
  let b : TimestampBatch.Binding := ⟨name, true, TimeSeriesTimestamp.Arrow.utc unit⟩
  have size : TimestampStream.Writer.Internal.schemaSize b =
      80 + TimestampStream.Writer.Internal.nameFragmentSize name := by
    change 72 + (TimestampStream.Writer.Internal.nameFragmentSize name + 8) = _
    omega
  have fits : TimestampStream.Writer.Internal.schemaSize b ≤ ({} : Limits).metadataBytes := by
    rw [size]
    change 133 + name.utf8ByteSize ≤ 1048576 at cap
    simp only [TimestampStream.Writer.Internal.nameFragmentSize, Arrow.Writer.padding]
    omega
  obtain ⟨records, _, _, len, _, _, read, emit⟩ :=
    TimestampStream.Writer.emit_batches_of_supported (binding := b) rfl (.inr rfl)
      fits [xs] (by simp) (by simpa using rows)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at len read emit
  refine ⟨_, by omega, ?_, emit, read⟩
  simp [TimeSeriesTimestamp.FeatherV1.emitTimestampColumnAtToArrowIpc,
    readFile_complete wire, adapt_utc policy units selected, b, emit, Except.mapError, Bind.bind, Except.bind]

end Silmaril.Proofs.Formats.Feather.V1.Physical.Timestamp
