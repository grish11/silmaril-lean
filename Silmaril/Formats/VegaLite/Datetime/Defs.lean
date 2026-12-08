module

public import Silmaril.Formats.VegaLite.Defs
public import Silmaril.Formats.DatetimeInterop.Defs
public import Silmaril.Formats.RFC3339.Defs
public import Silmaril.Formats.ISO8601.Defs
public import Silmaril.Numeric.Gregorian.Defs

/-! # Vega-Lite temporal support with datetime bridge

This module provides the concrete datetime representation for Vega-Lite
specifications and bridges it to the existing datetime formalization:

- `Silmaril.Formats.RFC3339` for text parsing
- `Silmaril.Formats.DatetimeInterop` for projection to nanosecond ticks
- `Silmaril.Numeric.Timestamp` for epoch-relative arithmetic
- `Silmaril.Numeric.Gregorian` for calendar dates
- `Silmaril.Formats.ISO8601` for offset datetime with known offsets

**Temporal strategy.** Vega-Lite datetime literals are either:
1. RFC 3339 / ISO 8601 strings parsed through the existing text codec, or
2. Component objects `{ year, month, day, hours, minutes, seconds, milliseconds }`
   that name Gregorian calendar fields directly.

The `DatetimeStrategy` parameter lets callers choose UTC or local interpretation,
precision bounds, and timezone handling. The `VLDatetime` type below is the
concrete `Temporal` parameter for the core AST.

**Precision caveat.** Vega-Lite internally uses JavaScript `Date` (millisecond
precision, UTC epoch). This formalization retains nanosecond precision through
the existing `Silmaril.Formats.DatetimeInterop.Nanoseconds` type and explicitly marks the
precision boundary at the VL/runtime interface.

**Timezone caveat.** Vega-Lite's `timeUnit` with `utc: true` and `utc: false`
selects UTC vs. local interpretation. This formalization parameterizes the
local-time policy through `DatetimeStrategy.localOffset` rather than assuming
any particular timezone database.
-/

@[expose] public section

namespace Silmaril.Formats.VegaLite.Datetime

-- Uses fully qualified names for cross-region references to avoid
-- ambiguity with same-named fields (month, day, etc.).

/-- Component-form datetime literal, following Vega-Lite's DateTime object.
Month is 0-indexed internally (January = 0, December = 11), matching the VL
spec. The `toCivilDate` bridge adds 1 for the Gregorian 1-indexed convention.
Day-of-month (`date`) is 1-indexed when present. -/
structure DatetimeComponents where
  year : Int
  month : Fin 12 := ⟨0, by omega⟩   -- 0-indexed (Jan=0) per VL spec
  date : Option Nat := none            -- 1-indexed day of month
  day : Option (Fin 7) := none         -- day of week (0=Sunday per VL)
  hours : Fin 24 := ⟨0, by omega⟩
  minutes : Fin 60 := ⟨0, by omega⟩
  seconds : Fin 60 := ⟨0, by omega⟩
  milliseconds : Fin 1000 := ⟨0, by omega⟩
  utc : Bool := false
  deriving DecidableEq, Repr

/-- The concrete datetime representation for Vega-Lite. This is the
`Temporal` type parameter supplied to the core AST. -/
inductive VLDatetime where
  /-- An RFC 3339 / ISO 8601 date-time string. -/
  | text (value : String)
  /-- A component-form datetime literal. -/
  | components (value : DatetimeComponents)
  /-- A Unix epoch millisecond timestamp (JavaScript Date.now()). -/
  | epochMillis (value : Int)
  deriving DecidableEq, Repr

/-- Precision levels for the datetime bridge. These match the
`ColumnarTimestamp.Parquet.TimeUnit` constructors (millis/micros/nanos). -/
inductive DatetimePrecision where
  | millisecond | microsecond | nanosecond
  deriving DecidableEq, Repr

/-- Convert to the shared `TickUnit` representation. -/
def DatetimePrecision.toTickUnit : DatetimePrecision → Silmaril.Numeric.Timestamp.TickUnit
  | .millisecond => .millisecond
  | .microsecond => .microsecond
  | .nanosecond => .nanosecond

structure DatetimeStrategy where
  /-- Whether to use UTC or local time for component datetimes. -/
  defaultUtc : Bool := false
  /-- The local UTC offset in minutes, when local time is selected.
  `none` means the offset is unknown (platform-dependent). -/
  localOffset : Option Int := none
  /-- Maximum fractional second precision. VL uses milliseconds
  natively; the bridge can retain higher precision from RFC 3339 sources. -/
  maxPrecision : DatetimePrecision := .millisecond
  deriving DecidableEq, Repr

/-- Errors that can occur during datetime projection. -/
inductive DatetimeError where
  | parseError (input : String) (error : Silmaril.Formats.RFC3339.Error)
  | invalidDate (year : Int) (month day : Nat)
  | leapSecond
  | subPrecision
  | unknownLocalOffset
  | conversionError (error : Silmaril.Numeric.Timestamp.ConversionError)
  deriving DecidableEq, Repr

/-- Convert component form to a Gregorian CivilDate. The VL spec uses
0-indexed months (Jan=0), so we add 1 for the Gregorian convention. -/
def DatetimeComponents.toCivilDate (dt : DatetimeComponents) : Silmaril.Numeric.Gregorian.CivilDate :=
  { year := dt.year
    month := dt.month.val + 1
    day := dt.date.getD 1 }

/-- Project an RFC 3339 text datetime to nanosecond ticks, using the
existing `Silmaril.Formats.DatetimeInterop.ofRFC3339` bridge. -/
def projectText (input : String) :
    Except DatetimeError (Silmaril.Formats.DatetimeInterop.Projection Silmaril.Formats.RFC3339.DateTime) := do
  let parsed ← (Silmaril.Formats.RFC3339.parse input).mapError (.parseError input)
  (Silmaril.Formats.DatetimeInterop.ofRFC3339 parsed).mapError fun
    | .leapSecond => .leapSecond
    | .subnanosecond => .subPrecision

/-- Project component-form datetime to nanosecond ticks.
Uses the ISO 8601 path for calendar validation and tick computation. -/
def projectComponents (dt : DatetimeComponents) (strategy : DatetimeStrategy) :
    Except DatetimeError Silmaril.Formats.DatetimeInterop.Nanoseconds := do
  let civilDate := dt.toCivilDate
  match civilDate.toEpochDay? with
  | none => throw (DatetimeError.invalidDate dt.year (dt.month.val + 1) (dt.date.getD 1))
  | some epochDay =>
    let nanos := dt.milliseconds.val * 1000000
    let seconds : Int := epochDay * 86400 +
      (dt.hours.val : Int) * 3600 + (dt.minutes.val : Int) * 60 + dt.seconds.val
    let utcNanos := seconds * 1000000000 + nanos
    if dt.utc || strategy.defaultUtc then
      return ⟨utcNanos⟩
    else match strategy.localOffset with
      | some offset => return ⟨utcNanos - offset * 60000000000⟩
      | none => throw DatetimeError.unknownLocalOffset

/-- Project epoch milliseconds to nanosecond ticks. -/
def projectEpochMillis (ms : Int) : Silmaril.Formats.DatetimeInterop.Nanoseconds :=
  ⟨ms * 1000000⟩

/-- Project any VLDatetime to nanosecond ticks. This is the main bridge
function connecting the VL temporal type to the existing datetime APIs. -/
def project (dt : VLDatetime) (strategy : DatetimeStrategy) :
    Except DatetimeError Silmaril.Formats.DatetimeInterop.Nanoseconds :=
  match dt with
  | .text s => (projectText s).map (·.ticks)
  | .components c => projectComponents c strategy
  | .epochMillis ms => .ok (projectEpochMillis ms)

/-- Encode projected ticks to a signed 64-bit payload at the strategy's
precision, using the existing `Silmaril.Formats.DatetimeInterop.encode` bridge. -/
def encodePayload (ticks : Silmaril.Formats.DatetimeInterop.Nanoseconds) (strategy : DatetimeStrategy) :
    Except DatetimeError Int64 :=
  let unit := match strategy.maxPrecision with
    | .millisecond => Silmaril.Formats.ColumnarTimestamp.Parquet.TimeUnit.millis
    | .microsecond => Silmaril.Formats.ColumnarTimestamp.Parquet.TimeUnit.micros
    | .nanosecond => Silmaril.Formats.ColumnarTimestamp.Parquet.TimeUnit.nanos
  (Silmaril.Formats.DatetimeInterop.encode unit ticks).mapError fun
    | .precisionLoss => DatetimeError.subPrecision
    | .outOfRange => DatetimeError.conversionError .outOfRange

/-- Full pipeline: project a VL datetime and encode it at the given precision. -/
def projectAndEncode (dt : VLDatetime) (strategy : DatetimeStrategy) :
    Except DatetimeError Int64 := do
  let ticks ← project dt strategy
  encodePayload ticks strategy

/-- Parse an RFC 3339 string and return the UTC epoch day for date-only
grouping (Vega-Lite `timeUnit: "yearmonthdate"`). Uses the existing
`Silmaril.Formats.RFC3339.DateTime.utcEpochDay`. -/
def utcEpochDay (input : String) : Except DatetimeError Int := do
  let parsed ← (Silmaril.Formats.RFC3339.parse input).mapError (.parseError input)
  return parsed.utcEpochDay

/-- Extract Gregorian year/month/day from a projected datetime for
timeUnit decomposition. This is the inverse direction of the bridge:
from ticks back to calendar components. -/
def ticksToComponents (ticks : Silmaril.Formats.DatetimeInterop.Nanoseconds) :
    DatetimeComponents :=
  let totalSeconds := ticks.ticks / 1000000000
  let epochDay := totalSeconds / 86400
  let daySeconds := totalSeconds % 86400
  -- Handle negative timestamps: adjust to positive day offset
  let (adjustedDay, adjustedSeconds) :=
    if daySeconds < 0 then (epochDay - 1, daySeconds + 86400) else (epochDay, daySeconds)
  let civilDate : Silmaril.Numeric.Gregorian.CivilDate := Silmaril.Numeric.Gregorian.CivilDate.ofEpochDay adjustedDay
  let h := adjustedSeconds / 3600
  let m := (adjustedSeconds % 3600) / 60
  let s := adjustedSeconds % 60
  let millis := (ticks.ticks % 1000000000).toNat / 1000000
  { year := civilDate.year
    month := ⟨(civilDate.month - 1) % 12, by omega⟩
    date := some civilDate.day
    hours := ⟨h.toNat % 24, by omega⟩
    minutes := ⟨m.toNat % 60, by omega⟩
    seconds := ⟨s.toNat % 60, by omega⟩
    milliseconds := ⟨millis % 1000, by omega⟩
    utc := true }

end Silmaril.Formats.VegaLite.Datetime
