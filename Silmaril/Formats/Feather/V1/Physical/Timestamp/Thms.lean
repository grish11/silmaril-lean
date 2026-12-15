module

public import Silmaril.Formats.TimeSeriesTimestamp.Defs
import Silmaril.Proofs.Formats.Feather.V1.Physical.Timestamp

public section

namespace Silmaril.Formats.Feather.V1.Physical

open Silmaril.Formats Silmaril.Formats.Arrow Silmaril.Formats.Feather.V1
open Silmaril.Numeric.Timestamp (TickUnit)
open Silmaril.Formats.TimeSeriesTimestamp (TimezonePolicy)

/-- Either instant policy preserves the exact name, unit and nullable signed
ticks of a selected INT64 UTC timestamp. Codes 0–3 select s, ms, μs and ns. -/
theorem adapt_utc {columns : List PhysicalColumn} {index : Nat} {xs : List (Option Int64)}
    (policy : TimezonePolicy) {name : String} {code : Nat} {unit : TickUnit}
    (units : TimeSeriesTimestamp.FeatherV1.tickUnit? code = some unit)
    (selected : columns[index]? = some ⟨name, .int64, .temporal (.timestamp code "UTC")
      (xs.map (Option.map Fixed.Scalar.int64))⟩) :
    let b : TimestampBatch.Binding := ⟨name, true, TimeSeriesTimestamp.Arrow.utc unit⟩
    TimeSeriesTimestamp.FeatherV1.observeTimestampColumnAtToArrowObservation policy index columns =
      .ok ⟨b, xs.map (Option.map b.metadata.decode)⟩ :=
  Proofs.Formats.Feather.V1.Physical.Timestamp.adapt_utc policy units selected

/-- An independent mixed-file witness and a selected UTC timestamp suffice for
checked one-batch IPC emission and native readback under the default budgets.
The UTC schema has 133 fixed bytes before padding. Rounding its size up
to eight bytes preserves the aligned default limit. An empty zone denotes a
wall clock. Other nonempty zones exceed the stream writer's profile even
under the permissive instant policy. -/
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
      TimestampStream.read {} ipc = .ok ⟨b, [slots]⟩ :=
  Proofs.Formats.Feather.V1.Physical.Timestamp.wire_utc_toArrowIpc wire policy units cap rows selected

end Silmaril.Formats.Feather.V1.Physical
