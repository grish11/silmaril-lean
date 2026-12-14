module

public import Silmaril.Formats.TimeSeriesTimestamp.Defs
public import Silmaril.Formats.Arrow.TimestampStream.Thms
public import Silmaril.Formats.Arrow.TimestampStream.Writer.Thms
import Silmaril.Proofs.Formats.TimeSeriesTimestamp.Contracts

/-! # Checked laws for format-facing time-series timestamp profiles

Exact round-trip, partiality, range, grid-alignment, wall-clock/instant
separation, SQLite non-affinity, SQL explicit-order, and `FormatRelation` laws
for `Silmaril.Formats.TimeSeriesTimestamp`.
-/

public section

namespace Silmaril.Formats.TimeSeriesTimestamp

open Silmaril.Numeric.Timestamp
open Silmaril.Numeric.UnixRepresentation (CivilTime)
open Silmaril.Formats.ColumnarTimestamp (LocalDateTime)
open Silmaril.Relational
open Silmaril.SQLite.Relational (Affinity SqlValue Text)

/-! ## Column and table helpers -/

/-- Successful column decoding preserves the exact row count. -/
theorem decodeColumn_length {Cell : Type*} {decode : Cell → Except DecodeError Instant}
    {cells : List Cell} {instants : List Instant}
    (h : decodeColumn decode cells = .ok instants) :
    instants.length = cells.length :=
  Proofs.Formats.TimeSeriesTimestamp.decodeColumnAux_length h

/-- Successful column decoding preserves exact row order (including repeated timestamps). -/
theorem decodeColumn_getElem {Cell : Type*} {decode : Cell → Except DecodeError Instant}
    {cells : List Cell} {instants : List Instant}
    (h : decodeColumn decode cells = .ok instants) :
    ∀ (i : Nat) (hi : i < cells.length),
      decode cells[i] = .ok (instants[i]'(by rw [decodeColumn_length h]; exact hi)) :=
  Proofs.Formats.TimeSeriesTimestamp.decodeColumnAux_getElem h

/-- The `Except` and `Option` column decoders agree on success and failure. -/
theorem decodeColumn_toOption {Cell : Type*} (decode : Cell → Except DecodeError Instant)
    (cells : List Cell) :
    (decodeColumn decode cells).toOption = decodeColumn? (fun c => (decode c).toOption) cells :=
  Proofs.Formats.TimeSeriesTimestamp.decodeColumnAux_toOption decode 0 cells

/-- Row and aligned-column timestamp projections agree identically. -/
@[simp] theorem decodeAlignedColumn_ofRows {I Kind : Type*} {kind : I → Kind}
    {Cell : Kind → Type*} (table : Relational.Table kind Cell) (timeCol : I)
    (decode : Cell (kind timeCol) → Except DecodeError Instant) :
    decodeAlignedColumn (AlignedColumns.ofRows table) timeCol decode =
      decodeTableColumn table timeCol decode :=
  Proofs.Formats.TimeSeriesTimestamp.decodeAlignedColumn_ofRows table timeCol decode

/-- Row and aligned-column `Option` timestamp projections agree identically. -/
@[simp] theorem decodeAlignedColumn?_ofRows {I Kind : Type*} {kind : I → Kind}
    {Cell : Kind → Type*} (table : Relational.Table kind Cell) (timeCol : I)
    (decode : Cell (kind timeCol) → Option Instant) :
    decodeAlignedColumn? (AlignedColumns.ofRows table) timeCol decode =
      decodeTableColumn? table timeCol decode :=
  Proofs.Formats.TimeSeriesTimestamp.decodeAlignedColumn?_ofRows table timeCol decode

/-! ## Parquet INT64 TIMESTAMP laws -/

namespace Parquet

/-- Wall-clock Parquet columns (`isAdjustedToUTC = false`) are never decoded as UTC instants. -/
theorem decodeCell_wallClock {descriptor : Descriptor} (h : descriptor.isAdjustedToUTC = false)
    (cell : Option Int64) :
    decodeCell descriptor cell = .error .wallClockNotInstant := by
  simp [decodeCell, h]

/-- Null cells in a UTC-adjusted Parquet column report `.nullCell`. -/
theorem decodeCell_null {descriptor : Descriptor} (h : descriptor.isAdjustedToUTC = true) :
    decodeCell descriptor none = .error .nullCell := by
  simp [decodeCell, h]

/-- Present cells in a UTC-adjusted Parquet column decode via `DatetimeInterop.decode`. -/
theorem decodeCell_some {descriptor : Descriptor} (h : descriptor.isAdjustedToUTC = true)
    (payload : Int64) :
    decodeCell descriptor (some payload) = .ok (DatetimeInterop.decode descriptor.unit payload) := by
  simp [decodeCell, h]

/-- Encoding a UTC instant into a wall-clock Parquet column is rejected. -/
theorem encodeCell_wallClock {descriptor : Descriptor} (h : descriptor.isAdjustedToUTC = false)
    (instant : Instant) :
    encodeCell descriptor instant = .error .wallClockNotInstant := by
  simp [encodeCell, encodeInt64, h, Except.map]

/-- Exact characterization of successful signed 64-bit Parquet encoding. -/
theorem encodeInt64_eq_ok_iff {descriptor : Descriptor} {instant : Instant} {payload : Int64} :
    encodeInt64 descriptor instant = .ok payload ↔
      descriptor.isAdjustedToUTC = true ∧
        DatetimeInterop.decode descriptor.unit payload = instant :=
  Proofs.Formats.TimeSeriesTimestamp.parquet_encodeInt64_eq_ok_iff

/-- Round-trip: encoding then decoding a Parquet cell recovers the exact `Instant`. -/
theorem decodeCell_encodeCell {descriptor : Descriptor} {instant : Instant} {cell : Option Int64}
    (h : encodeCell descriptor instant = .ok cell) :
    decodeCell descriptor cell = .ok instant :=
  Proofs.Formats.TimeSeriesTimestamp.parquet_decodeCell_encodeCell h

/-- Round-trip: decoding then re-encoding an admitted Parquet cell recovers the exact cell. -/
theorem encodeCell_decodeCell {descriptor : Descriptor} {cell : Option Int64} {instant : Instant}
    (h : decodeCell descriptor cell = .ok instant) :
    encodeCell descriptor instant = .ok cell :=
  Proofs.Formats.TimeSeriesTimestamp.parquet_encodeCell_decodeCell h

/-- Exact representability: UTC-adjusted metadata, unit grid alignment, and INT64 bounds. -/
theorem encodeCell_succeeds_iff (descriptor : Descriptor) (instant : Instant) :
    (∃ cell, encodeCell descriptor instant = .ok cell) ↔
      descriptor.isAdjustedToUTC = true ∧
        let scale := descriptor.unit.tickUnit.nanosecondsPerTick
        instant.ticks % scale = 0 ∧
          Int64.minValue.toInt ≤ instant.ticks / scale ∧
          instant.ticks / scale ≤ Int64.maxValue.toInt :=
  Proofs.Formats.TimeSeriesTimestamp.parquet_encodeCell_succeeds_iff descriptor instant

/-- Sub-unit misalignment fails with `.precisionLoss` before range checking. -/
theorem encodeInt64_precisionLoss_iff {descriptor : Descriptor}
    (h : descriptor.isAdjustedToUTC = true) (instant : Instant) :
    encodeInt64 descriptor instant = .error (.conversion .precisionLoss) ↔
      instant.ticks % descriptor.unit.tickUnit.nanosecondsPerTick ≠ 0 :=
  Proofs.Formats.TimeSeriesTimestamp.parquet_encodeInt64_precisionLoss_iff h instant

/-- Aligned instants outside the signed 64-bit range fail with `.outOfRange`. -/
theorem encodeInt64_outOfRange_iff {descriptor : Descriptor}
    (h : descriptor.isAdjustedToUTC = true) (instant : Instant) :
    let scale := descriptor.unit.tickUnit.nanosecondsPerTick
    encodeInt64 descriptor instant = .error (.conversion .outOfRange) ↔
      instant.ticks % scale = 0 ∧
        ¬ (Int64.minValue.toInt ≤ instant.ticks / scale ∧
           instant.ticks / scale ≤ Int64.maxValue.toInt) :=
  Proofs.Formats.TimeSeriesTimestamp.parquet_encodeInt64_outOfRange_iff h instant

/-- Typed leaf decoding agrees with raw signed 64-bit payload decoding. -/
theorem decodeTicks_ofInt64 (descriptor : Descriptor) (payload : Int64) :
    decodeTicks descriptor (some (descriptor.decode payload)) =
      decodeCell descriptor (some payload) :=
  Proofs.Formats.TimeSeriesTimestamp.parquet_decodeTicks_ofInt64 descriptor payload

/-- UTC-adjusted Parquet columns are rejected on the wall-clock decoding path. -/
theorem decodeLocalCell_instant {descriptor : Descriptor} (h : descriptor.isAdjustedToUTC = true)
    (cell : Option Int64) :
    decodeLocalCell descriptor cell = .error .instantNotWallClock := by
  simp [decodeLocalCell, h]

/-- Successful `LocalDateTime` decoding round-trips back to the exact `LocalReading`. -/
theorem decodeLocalDateTime_toTicks? {descriptor : Descriptor} {cell : Option Int64}
    {dt : LocalDateTime} (h : decodeLocalDateTime descriptor cell = .ok dt) :
    ∃ localTicks, decodeLocalCell descriptor cell = .ok localTicks ∧
      dt.toTicks? = some localTicks :=
  Proofs.Formats.TimeSeriesTimestamp.parquet_decodeLocalDateTime_toTicks? h

end Parquet

/-! ## Arrow / Feather V2 TIMESTAMP laws -/

namespace Arrow

/-- Unzoned Arrow / Feather V2 columns (`none` or `some ""`) are rejected as wall-clock. -/
theorem decodeCell_noZone {policy : TimezonePolicy} {metadata : Metadata}
    (h : metadata.timezoneAnnotation = none) (cell : Option Int64) :
    decodeCell policy metadata cell = .error .wallClockNotInstant := by
  simp [decodeCell, checkInstantMetadata, h, Bind.bind, Except.bind]

/-- An empty timezone string `some ""` is treated identically to an absent timezone. -/
theorem decodeCell_emptyTimezone (policy : TimezonePolicy) (unit : TickUnit)
    (cell : Option Int64) :
    decodeCell policy ⟨unit, some ""⟩ cell = .error .wallClockNotInstant :=
  decodeCell_noZone (by simp [ColumnarTimestamp.Arrow.Metadata.timezoneAnnotation]) cell

/-- Under `.utcOnly`, any nonempty non-`"UTC"` timezone string is explicitly rejected. -/
theorem decodeCell_utcOnly_rejects {unit : TickUnit} {tz : String}
    (hne : tz ≠ "") (hutc : tz ≠ "UTC") (cell : Option Int64) :
    decodeCell .utcOnly ⟨unit, some tz⟩ cell = .error (.unsupportedTimezone tz) :=
  Proofs.Formats.TimeSeriesTimestamp.arrow_decodeCell_utcOnly_rejects hne hutc cell

/-- Under `.anyNonEmpty`, any two nonempty display timezones with the same unit denote
the exact same `Instant` (matching Arrow Columnar 1.5). -/
theorem decodeCell_anyNonEmpty_zone_invariant {unit : TickUnit} {tz₁ tz₂ : String}
    (h₁ : tz₁ ≠ "") (h₂ : tz₂ ≠ "") (cell : Option Int64) :
    decodeCell .anyNonEmpty ⟨unit, some tz₁⟩ cell =
      decodeCell .anyNonEmpty ⟨unit, some tz₂⟩ cell :=
  Proofs.Formats.TimeSeriesTimestamp.arrow_decodeCell_anyNonEmpty_zone_invariant h₁ h₂ cell

/-- Exact characterization of successful signed 64-bit Arrow / Feather V2 encoding. -/
theorem encodeInt64_eq_ok_iff {policy : TimezonePolicy} {metadata : Metadata}
    {instant : Instant} {payload : Int64} :
    encodeInt64 policy metadata instant = .ok payload ↔
      (∃ tz, checkInstantMetadata policy metadata = .ok tz) ∧
        (Ticks.ofInt64 .utcInstant metadata.unit payload).denote = instant :=
  Proofs.Formats.TimeSeriesTimestamp.arrow_encodeInt64_eq_ok_iff

/-- Round-trip: encoding then decoding an Arrow / Feather V2 cell recovers the exact `Instant`. -/
theorem decodeCell_encodeCell {policy : TimezonePolicy} {metadata : Metadata}
    {instant : Instant} {cell : Option Int64}
    (h : encodeCell policy metadata instant = .ok cell) :
    decodeCell policy metadata cell = .ok instant :=
  Proofs.Formats.TimeSeriesTimestamp.arrow_decodeCell_encodeCell h

/-- Round-trip: decoding then re-encoding an admitted Arrow / Feather V2 cell recovers the cell. -/
theorem encodeCell_decodeCell {policy : TimezonePolicy} {metadata : Metadata}
    {cell : Option Int64} {instant : Instant}
    (h : decodeCell policy metadata cell = .ok instant) :
    encodeCell policy metadata instant = .ok cell :=
  Proofs.Formats.TimeSeriesTimestamp.arrow_encodeCell_decodeCell h

/-- Exact representability: admitted timezone, unit grid alignment, and INT64 bounds. -/
theorem encodeCell_succeeds_iff (policy : TimezonePolicy) (metadata : Metadata)
    (instant : Instant) :
    (∃ cell, encodeCell policy metadata instant = .ok cell) ↔
      (∃ tz, checkInstantMetadata policy metadata = .ok tz) ∧
        let scale := metadata.unit.nanosecondsPerTick
        instant.ticks % scale = 0 ∧
          Int64.minValue.toInt ≤ instant.ticks / scale ∧
          instant.ticks / scale ≤ Int64.maxValue.toInt :=
  Proofs.Formats.TimeSeriesTimestamp.arrow_encodeCell_succeeds_iff policy metadata instant

/-- Cross-format correspondence: a successful Arrow → Parquet conversion via
`ColumnarTimestamp.Arrow.Metadata.toParquet` preserves the decoded `Instant`. -/
theorem decodeCell_toParquet {policy : TimezonePolicy} {metadata : Metadata}
    {unit : ColumnarTimestamp.Parquet.TimeUnit} {input output : Int64} {tz : String}
    (htz : checkInstantMetadata policy metadata = .ok tz)
    (hconv : metadata.toParquet unit input = .ok output) :
    Parquet.decodeCell (metadata.parquet unit) (some output) =
      decodeCell policy metadata (some input) :=
  Proofs.Formats.TimeSeriesTimestamp.arrow_decodeCell_toParquet htz hconv

/-- Cross-format correspondence: a successful UTC Parquet → Arrow conversion via
`ColumnarTimestamp.Parquet.Metadata.toArrow` preserves the decoded `Instant` under
both timezone policies (since the target carries canonical `"UTC"`). -/
theorem decodeCell_ofParquet {policy : TimezonePolicy}
    {unit : ColumnarTimestamp.Parquet.TimeUnit} {target : TickUnit} {input output : Int64}
    (hconv : (Parquet.utc unit).toArrow target input = .ok output) :
    decodeCell policy ((Parquet.utc unit).arrow target) (some output) =
      Parquet.decodeCell (Parquet.utc unit) (some input) :=
  Proofs.Formats.TimeSeriesTimestamp.arrow_decodeCell_ofParquet hconv

/-- Checked `Arrow.TimestampBatch` slot decoding agrees with raw `Int64` payload decoding. -/
theorem decodeBindingCell_ofInt64 (policy : TimezonePolicy)
    (binding : Formats.Arrow.TimestampBatch.Binding) (payload : Int64) :
    decodeBindingCell policy binding (some (binding.metadata.decode payload)) =
      decodeCell policy binding.metadata (some payload) :=
  Proofs.Formats.TimeSeriesTimestamp.arrow_decodeBindingCell_ofInt64 policy binding payload

/-- Zoned Arrow / Feather V2 columns are rejected on the wall-clock decoding path. -/
theorem decodeLocalCell_zoned {metadata : Metadata}
    (h : metadata.timezoneAnnotation.isSome = true) (cell : Option Int64) :
    decodeLocalCell metadata cell = .error .instantNotWallClock := by
  simp [decodeLocalCell, h]

/-- Successful wall-clock `LocalDateTime` decoding round-trips back to `LocalReading`. -/
theorem decodeLocalDateTime_toTicks? {metadata : Metadata} {cell : Option Int64}
    {dt : LocalDateTime} (h : decodeLocalDateTime metadata cell = .ok dt) :
    ∃ localTicks, decodeLocalCell metadata cell = .ok localTicks ∧
      dt.toTicks? = some localTicks :=
  Proofs.Formats.TimeSeriesTimestamp.arrow_decodeLocalDateTime_toTicks? h

end Arrow

/-! ## Feather V1 TIMESTAMP laws -/

namespace FeatherV1

/-- Feather V1 `DateMetadata` is not a timestamp profile. -/
theorem decodeCell_date (policy : TimezonePolicy) (cell : Option Scalar) :
    decodeCell policy .date cell = .error (.invalidFeatherTemporal .date) := rfl

/-- Feather V1 `TimeMetadata` is not a timestamp profile. -/
theorem decodeCell_time (policy : TimezonePolicy) (unitCode : Nat) (cell : Option Scalar) :
    decodeCell policy (.time unitCode) cell = .error (.invalidFeatherTemporal (.time unitCode)) := rfl

/-- Feather V1 `TimestampMetadata` with empty timezone `""` is rejected as wall-clock. -/
theorem decodeCell_noZone {policy : TimezonePolicy} {unitCode : Nat}
    (hu : unitCode ≤ 3) (cell : Option Scalar) :
    decodeCell policy (.timestamp unitCode "") cell = .error .wallClockNotInstant :=
  Proofs.Formats.TimeSeriesTimestamp.featherV1_decodeCell_noZone hu cell

/-- Valid Feather V1 timestamp cells agree with the lifted Arrow / Feather V2 decoder. -/
theorem decodeCell_matches_arrow {policy : TimezonePolicy} {temporal : Temporal}
    {metadata : Arrow.Metadata} (hm : toArrowMetadata temporal = .ok metadata)
    (payload : Option Int64) :
    decodeCell policy temporal (payload.map .int64) = Arrow.decodeCell policy metadata payload :=
  Proofs.Formats.TimeSeriesTimestamp.featherV1_decodeCell_matches_arrow hm payload

/-- Round-trip: encoding then decoding a Feather V1 timestamp cell recovers `Instant`. -/
theorem decodeCell_encodeCell {policy : TimezonePolicy} {temporal : Temporal}
    {instant : Instant} {cell : Option Scalar}
    (h : encodeCell policy temporal instant = .ok cell) :
    decodeCell policy temporal cell = .ok instant :=
  Proofs.Formats.TimeSeriesTimestamp.featherV1_decodeCell_encodeCell h

/-- Round-trip: decoding then re-encoding an admitted Feather V1 cell recovers the cell. -/
theorem encodeCell_decodeCell {policy : TimezonePolicy} {temporal : Temporal}
    {cell : Option Scalar} {instant : Instant}
    (h : decodeCell policy temporal cell = .ok instant) :
    encodeCell policy temporal instant = .ok cell :=
  Proofs.Formats.TimeSeriesTimestamp.featherV1_encodeCell_decodeCell h

/-- Zoned Feather V1 timestamp columns are rejected on the wall-clock decoding path. -/
theorem decodeLocalCell_zoned {unitCode : Nat} {tz : String}
    (hu : unitCode ≤ 3) (htz : tz ≠ "") (cell : Option Scalar) :
    decodeLocalCell (.timestamp unitCode tz) cell = .error .instantNotWallClock :=
  Proofs.Formats.TimeSeriesTimestamp.featherV1_decodeLocalCell_zoned hu htz cell

/-- Successful nullable timestamp-slot observation is exactly the ordered row-wise
mapping that keeps nulls and converts each present `INT64` payload using the
metadata unit. -/
theorem observeTimestampCells_eq_ok_iff {unit : TickUnit} {start : Nat}
    {rawCells : List (Option Scalar)} {observed : List (Option Instant)} :
    observeTimestampCells unit start rawCells = .ok observed ↔
      rawCells.mapM (fun
        | none => some none
        | some (.int64 payload) =>
            some (some (Ticks.ofInt64 .utcInstant unit payload).denote)
        | some _ => none) = some observed :=
  Proofs.Formats.TimeSeriesTimestamp.featherV1_observeTimestampCells_eq_ok_iff

/-- Successful mixed Feather V1 timestamp-column observation carries exact temporal
metadata, `INT64` storage, policy acceptance, and the ordered nullable slot
conversion induced by the metadata unit. -/
theorem observeTimestampColumn_sound {policy : TimezonePolicy}
    {column : Formats.Feather.V1.Physical.PhysicalColumn}
    {observed : TimestampColumnObservation} :
    observeTimestampColumn policy column = .ok observed →
      ∃ metadata tz rawCells,
        column.cells = .temporal observed.metadata rawCells ∧
        column.type = .int64 ∧
        observed.name = column.name ∧
        toArrowMetadata observed.metadata = .ok metadata ∧
        Arrow.checkInstantMetadata policy metadata = .ok tz ∧
        rawCells.mapM (fun
          | none => some none
          | some (.int64 payload) =>
              some (some (Ticks.ofInt64 .utcInstant metadata.unit payload).denote)
          | some _ => none) = some observed.cells :=
  Proofs.Formats.TimeSeriesTimestamp.featherV1_observeTimestampColumn_sound

/-- If a mixed Feather V1 physical column already has exact temporal metadata,
`INT64` storage, accepted policy metadata, and the required ordered nullable slot
conversion, then timestamp observation succeeds with that exact result. -/
theorem observeTimestampColumn_complete {policy : TimezonePolicy}
    {name : String} {temporal : Temporal}
    {rawCells : List (Option Scalar)} {metadata : Arrow.Metadata} {tz : String}
    {cells : List (Option Instant)}
    (hmd : toArrowMetadata temporal = .ok metadata)
    (htz : Arrow.checkInstantMetadata policy metadata = .ok tz)
    (hmap : rawCells.mapM (fun
      | none => some none
      | some (.int64 payload) =>
          some (some (Ticks.ofInt64 .utcInstant metadata.unit payload).denote)
      | some _ => none) = some cells) :
    observeTimestampColumn policy ⟨name, .int64, .temporal temporal rawCells⟩ =
      .ok ⟨name, temporal, cells⟩ :=
  Proofs.Formats.TimeSeriesTimestamp.featherV1_observeTimestampColumn_complete hmd htz hmap

/-- A temporal mixed physical column with a non-`INT64` declared storage type is
rejected before any slot conversion is attempted. -/
theorem observeTimestampColumn_notInt64 {policy : TimezonePolicy}
    {name : String} {type : Formats.Feather.V1.ValueType}
    {temporal : Temporal} {rawCells : List (Option Scalar)}
    (htype : type ≠ .int64) :
    observeTimestampColumn policy ⟨name, type, .temporal temporal rawCells⟩ =
      .error (.notInt64Column type) :=
  Proofs.Formats.TimeSeriesTimestamp.featherV1_observeTimestampColumn_notInt64 htype

/-- If the declared temporal metadata is present and `INT64`-typed but the chosen
policy rejects it (for example `.utcOnly` on a non-`UTC` zone or any empty zone),
observation fails with the corresponding metadata error. -/
theorem observeTimestampColumn_policy_rejects {policy : TimezonePolicy}
    {name : String} {temporal : Temporal}
    {rawCells : List (Option Scalar)} {metadata : Arrow.Metadata} {err : DecodeError}
    (hmd : toArrowMetadata temporal = .ok metadata)
    (hpolicy : Arrow.checkInstantMetadata policy metadata = .error err) :
    observeTimestampColumn policy ⟨name, .int64, .temporal temporal rawCells⟩ =
      .error (.metadata err) :=
  Proofs.Formats.TimeSeriesTimestamp.featherV1_observeTimestampColumn_policy_rejects
    hmd hpolicy

/-- A successful selected-column timestamp observation produced from the executable
mixed Feather V1 physical reader comes from some independent `Physical.Wire`
witness with the same chosen column, exact temporal metadata, policy acceptance,
and ordered nullable slot conversion. -/
theorem observeTimestampColumnAt_readFile_sound {input : KBytes}
    {framing : Formats.Feather.V1.LegacyFraming input} {policy : TimezonePolicy}
    {index : Nat} {observed : TimestampColumnObservation} :
    (match Formats.Feather.V1.Physical.readFile framing with
    | .ok columns => observeTimestampColumnAt policy index columns
    | .error _ => .error (.missingColumn index)) = .ok observed →
      ∃ table cells observation metadata tz rawCells,
        Formats.Feather.V1.Physical.Wire framing table cells observation ∧
        observation[index]? =
          some ⟨observed.name, .int64, .temporal observed.metadata rawCells⟩ ∧
        toArrowMetadata observed.metadata = .ok metadata ∧
        Arrow.checkInstantMetadata policy metadata = .ok tz ∧
        rawCells.mapM (fun
          | none => some none
          | some (.int64 payload) =>
              some (some (Ticks.ofInt64 .utcInstant metadata.unit payload).denote)
          | some _ => none) = some observed.cells :=
  Proofs.Formats.TimeSeriesTimestamp.featherV1_observeTimestampColumnAt_readFile_sound

/-- Conversely, any independent mixed Feather V1 `Physical.Wire` witness whose
selected column has the exact temporal metadata, accepted policy, and ordered
nullable `INT64` slot conversion yields the same successful executable selected-
column timestamp observation. -/
theorem observeTimestampColumnAt_readFile_complete {input : KBytes}
    {framing : Formats.Feather.V1.LegacyFraming input} {policy : TimezonePolicy}
    {index : Nat} {observed : TimestampColumnObservation}
    {table : Formats.Feather.V1.Table} {cells : List Formats.Feather.V1.Physical.Cells}
    {observation : List Formats.Feather.V1.Physical.PhysicalColumn}
    {metadata : Arrow.Metadata} {tz : String}
    {rawCells : List (Option Scalar)}
    (wire : Formats.Feather.V1.Physical.Wire framing table cells observation)
    (hindex : observation[index]? =
      some ⟨observed.name, .int64, .temporal observed.metadata rawCells⟩)
    (hmd : toArrowMetadata observed.metadata = .ok metadata)
    (htz : Arrow.checkInstantMetadata policy metadata = .ok tz)
    (hmap : rawCells.mapM (fun
      | none => some none
      | some (.int64 payload) =>
          some (some (Ticks.ofInt64 .utcInstant metadata.unit payload).denote)
      | some _ => none) = some observed.cells) :
    (match Formats.Feather.V1.Physical.readFile framing with
    | .ok columns => observeTimestampColumnAt policy index columns
    | .error _ => .error (.missingColumn index)) = .ok observed :=
  Proofs.Formats.TimeSeriesTimestamp.featherV1_observeTimestampColumnAt_readFile_complete
    wire hindex hmd htz hmap

/-- Semantic agreement only: this does not claim a Feather V1 ↔ Arrow byte
transcoder. If an independent Feather V1 `Physical.Wire` witness selects an
`INT64` timestamp column, and a checked Arrow `TimestampBatch` observation carries
corresponding lifted metadata plus the same ordered nullable signed ticks, then
under the same instant policy Feather's executable selected-column observation
returns exactly the Arrow-observed ordered nullable `Instant`s; otherwise the same
policy rejection is exposed as the corresponding Feather metadata error. -/
theorem observeTimestampColumnAt_readFile_agrees_with_arrowSlots {input : KBytes}
    {framing : Formats.Feather.V1.LegacyFraming input} {policy : TimezonePolicy}
    {index : Nat} {table : Formats.Feather.V1.Table}
    {cells : List Formats.Feather.V1.Physical.Cells}
    {observation : List Formats.Feather.V1.Physical.PhysicalColumn}
    {name : String} {temporal : Temporal}
    {rawCells : List (Option Scalar)}
    {binding : Formats.Arrow.TimestampBatch.Binding}
    {slots : Formats.Arrow.TimestampBatch.Column binding}
    (wire : Formats.Feather.V1.Physical.Wire framing table cells observation)
    (hindex : observation[index]? = some ⟨name, .int64, .temporal temporal rawCells⟩)
    (hmd : toArrowMetadata temporal = .ok binding.metadata)
    (hslots : List.Forall₂ (fun raw slot =>
      match raw, slot with
      | none, none => True
      | some (.int64 payload), some ticks => binding.metadata.decode payload = ticks
      | _, _ => False) rawCells slots) :
    match Arrow.checkInstantMetadata policy binding.metadata with
    | .ok _ =>
        (match Formats.Feather.V1.Physical.readFile framing with
        | .ok columns => observeTimestampColumnAt policy index columns
        | .error _ => .error (.missingColumn index)) =
          .ok ⟨name, temporal, slots.map (Option.map fun ticks => (⟨ticks.denote.ticks⟩ : Instant))⟩
    | .error err =>
        (match Formats.Feather.V1.Physical.readFile framing with
        | .ok columns => observeTimestampColumnAt policy index columns
        | .error _ => .error (.missingColumn index)) =
          .error (.column index (.metadata err)) :=
  Proofs.Formats.TimeSeriesTimestamp.featherV1_observeTimestampColumnAt_readFile_agrees_with_arrowSlots
    wire hindex hmd hslots

/-- Conditional reader agreement only: this does not claim Arrow reader
completeness or a Feather V1 ↔ Arrow byte transcoder. If the existing Arrow IPC
TIMESTAMP batch reader succeeds, and an independent Feather V1 `Physical.Wire`
witness selects an `INT64` timestamp column whose lifted metadata matches the
checked Arrow binding and whose ordered raw cells match the checked Arrow
validity bits and signed decoded words, then under the same instant policy
Feather's executable selected-column observation returns exactly the ordered
nullable `Instant`s observed by that successful Arrow batch read; otherwise the
same metadata rejection is exposed on the Feather side. -/
theorem observeTimestampColumnAt_readFile_agrees_with_arrowReadBatch {input : KBytes}
    {framing : Formats.Feather.V1.LegacyFraming input} {policy : TimezonePolicy}
    {index : Nat} {table : Formats.Feather.V1.Table}
    {cells : List Formats.Feather.V1.Physical.Cells}
    {observation : List Formats.Feather.V1.Physical.PhysicalColumn}
    {limits : Formats.Arrow.Limits}
    {schemaMetadata recordMetadata body : KBytes}
    {arrowObservation : Formats.Arrow.TimestampBatch.Observation}
    {temporal : Temporal}
    {rawCells : List (Option Scalar)}
    (wire : Formats.Feather.V1.Physical.Wire framing table cells observation)
    (hread : Formats.Arrow.TimestampBatch.readBatch limits schemaMetadata recordMetadata body =
      .ok arrowObservation)
    (hindex : observation[index]? =
      some ⟨arrowObservation.binding.name, .int64, .temporal temporal rawCells⟩)
    (hmd : toArrowMetadata temporal = .ok arrowObservation.binding.metadata)
    (hraw : ∀ {message view ticks},
      Formats.Arrow.readMessage limits recordMetadata = .ok message →
      Formats.Arrow.TimestampBatch.batchView limits arrowObservation.binding message body = .ok view →
      arrowObservation.binding.metadata.decodeBufferLE view.node.length view.values = .ok ticks →
      List.Forall₂ (fun raw entry =>
        match raw with
        | none => Formats.Arrow.Body.validAt view.validity entry.2 = some false
        | some (.int64 payload) =>
            Formats.Arrow.Body.validAt view.validity entry.2 = some true ∧
              arrowObservation.binding.metadata.decode payload = entry.1
        | some _ => False) rawCells ticks.zipIdx) :
    match Arrow.checkInstantMetadata policy arrowObservation.binding.metadata with
    | .ok _ =>
        (match Formats.Feather.V1.Physical.readFile framing with
        | .ok columns => observeTimestampColumnAt policy index columns
        | .error _ => .error (.missingColumn index)) =
          .ok ⟨arrowObservation.binding.name, temporal,
            arrowObservation.slots.map (Option.map fun ticks => (⟨ticks.denote.ticks⟩ : Instant))⟩
    | .error err =>
        (match Formats.Feather.V1.Physical.readFile framing with
        | .ok columns => observeTimestampColumnAt policy index columns
        | .error _ => .error (.missingColumn index)) =
          .error (.column index (.metadata err)) :=
  Proofs.Formats.TimeSeriesTimestamp.featherV1_observeTimestampColumnAt_readFile_agrees_with_arrowReadBatch
    wire hread hindex hmd hraw

/-- Construction plus agreement only: this does not claim a verified Feather V1
↔ Arrow byte transcoder. If the existing Arrow TIMESTAMP stream writer
successfully emits one batch from checked metadata and ordered nullable signed
ticks corresponding to an independent Feather V1 `Physical.Wire` witness,
then the existing Arrow reader recovers exactly that binding and batch, and
Feather's executable selected-column observation agrees with the emitted Arrow
slots under the same policy, or exposes the corresponding metadata rejection. -/
theorem observeTimestampColumnAt_readFile_agrees_with_arrowEmit {input : KBytes}
    {framing : Formats.Feather.V1.LegacyFraming input} {policy : TimezonePolicy}
    {index : Nat} {table : Formats.Feather.V1.Table}
    {cells : List Formats.Feather.V1.Physical.Cells}
    {observation : List Formats.Feather.V1.Physical.PhysicalColumn}
    {limits : Formats.Arrow.ObservationLimits}
    {binding : Formats.Arrow.TimestampBatch.Binding}
    {slots : Formats.Arrow.TimestampBatch.Column binding}
    {arrowWire : KBytes}
    {temporal : Temporal}
    {rawCells : List (Option Scalar)}
    (wire : Formats.Feather.V1.Physical.Wire framing table cells observation)
    (hemit : Formats.Arrow.TimestampStream.Writer.emit limits binding [slots] = .ok arrowWire)
    (hindex : observation[index]? =
      some ⟨binding.name, .int64, .temporal temporal rawCells⟩)
    (hmd : toArrowMetadata temporal = .ok binding.metadata)
    (hslots : List.Forall₂ (fun raw slot =>
      match raw, slot with
      | none, none => True
      | some (.int64 payload), some ticks => binding.metadata.decode payload = ticks
      | _, _ => False) rawCells slots) :
    Formats.Arrow.TimestampStream.read limits.ipc arrowWire = .ok ⟨binding, [slots]⟩ ∧
      match Arrow.checkInstantMetadata policy binding.metadata with
      | .ok _ =>
          (match Formats.Feather.V1.Physical.readFile framing with
          | .ok columns => observeTimestampColumnAt policy index columns
          | .error _ => .error (.missingColumn index)) =
            .ok ⟨binding.name, temporal,
              slots.map (Option.map fun ticks => (⟨ticks.denote.ticks⟩ : Instant))⟩
      | .error err =>
          (match Formats.Feather.V1.Physical.readFile framing with
          | .ok columns => observeTimestampColumnAt policy index columns
          | .error _ => .error (.missingColumn index)) =
            .error (.column index (.metadata err)) :=
  Proofs.Formats.TimeSeriesTimestamp.featherV1_observeTimestampColumnAt_readFile_agrees_with_arrowEmit
    wire hemit hindex hmd hslots

/-- Successful adaptation of one executable Feather V1 timestamp observation to
existing nullable single-batch Arrow TIMESTAMP writer input preserves the exact
field name, lifted unit/timezone metadata, and ordered nullable instant cells. -/
theorem toArrowObservation_sound {policy : TimezonePolicy}
    {observed : TimestampColumnObservation}
    {arrowObservation : Formats.Arrow.TimestampBatch.Observation}
    (h : toArrowObservation policy observed = .ok arrowObservation) :
    ∃ tz,
      arrowObservation.binding.name = observed.name ∧
      arrowObservation.binding.nullable = true ∧
      toArrowMetadata observed.metadata = .ok arrowObservation.binding.metadata ∧
      Arrow.checkInstantMetadata policy arrowObservation.binding.metadata = .ok tz ∧
      observed.cells = arrowObservation.slots.map
        (Option.map fun ticks => (⟨ticks.denote.ticks⟩ : Instant)) :=
  Proofs.Formats.TimeSeriesTimestamp.featherV1_toArrowObservation_sound h

/-- The thin direct adapter reuses the executable selected-column observation,
so any selected-column observation error is returned unchanged under `.observe`. -/
theorem observeTimestampColumnAtToArrowObservation_observe_error
    {policy : TimezonePolicy} {index : Nat}
    {columns : List Formats.Feather.V1.Physical.PhysicalColumn}
    {err : TableTimestampColumnError}
    (h : observeTimestampColumnAt policy index columns = .error err) :
    observeTimestampColumnAtToArrowObservation policy index columns = .error (.observe err) :=
  Proofs.Formats.TimeSeriesTimestamp.featherV1_observeTimestampColumnAtToArrowObservation_observe_error h

/-- Narrow nullable-profile construction only: this does not claim a general
Feather V1 ↔ Arrow byte transcoder. If an independent Feather V1 `Physical.Wire`
witness yields a selected timestamp-column observation whose thin direct adapter
successfully produces existing nullable single-batch Arrow TIMESTAMP writer
input, then successful existing Arrow emission reads back exactly the same
binding and slots, and the same executable Feather observation is related to
that readback by exact field name, lifted unit/timezone metadata, ordered signed
ticks, and null placement. -/
theorem observeTimestampColumnAtToArrowEmit {input : KBytes}
    {framing : Formats.Feather.V1.LegacyFraming input} {policy : TimezonePolicy}
    {index : Nat} {table : Formats.Feather.V1.Table}
    {cells : List Formats.Feather.V1.Physical.Cells}
    {observation : List Formats.Feather.V1.Physical.PhysicalColumn}
    {limits : Formats.Arrow.ObservationLimits}
    {arrowObservation : Formats.Arrow.TimestampBatch.Observation}
    {arrowWire : KBytes}
    (wire : Formats.Feather.V1.Physical.Wire framing table cells observation)
    (hadapt : observeTimestampColumnAtToArrowObservation policy index observation =
      .ok arrowObservation)
    (hemit : Formats.Arrow.TimestampStream.Writer.emit limits
      arrowObservation.binding [arrowObservation.slots] = .ok arrowWire) :
    Formats.Arrow.TimestampStream.read limits.ipc arrowWire =
        .ok ⟨arrowObservation.binding, [arrowObservation.slots]⟩ ∧
      ∃ observed : TimestampColumnObservation,
        (match Formats.Feather.V1.Physical.readFile framing with
        | .ok columns => observeTimestampColumnAt policy index columns
        | .error _ => .error (.missingColumn index)) = .ok observed ∧
        observed.name = arrowObservation.binding.name ∧
        arrowObservation.binding.nullable = true ∧
        toArrowMetadata observed.metadata = .ok arrowObservation.binding.metadata ∧
        observed.cells = arrowObservation.slots.map
          (Option.map fun ticks => (⟨ticks.denote.ticks⟩ : Instant)) :=
  Proofs.Formats.TimeSeriesTimestamp.featherV1_observeTimestampColumnAtToArrowEmit
    wire hadapt hemit

/-- Success-only composed bytes-to-bytes boundary for the supported single
selected Feather V1 timestamp → nullable single-batch Arrow IPC profile.
Given independent Feather V1 `Physical.Wire` evidence, a successful wrapper call
reads back exactly the emitted binding and ordered nullable ticks, and preserves
Feather's executable selected timestamp observation under the same policy. This
remains a narrow construction theorem, not a general Feather V1 ↔ Arrow byte
transcoder. -/
theorem emitTimestampColumnAtToArrowIpc_readback {input : KBytes}
    {framing : Formats.Feather.V1.LegacyFraming input} {policy : TimezonePolicy}
    {index : Nat} {table : Formats.Feather.V1.Table}
    {cells : List Formats.Feather.V1.Physical.Cells}
    {observation : List Formats.Feather.V1.Physical.PhysicalColumn}
    {limits : Formats.Arrow.ObservationLimits}
    {arrowWire : KBytes}
    (wire : Formats.Feather.V1.Physical.Wire framing table cells observation)
    (h : emitTimestampColumnAtToArrowIpc limits policy index framing = .ok arrowWire) :
    ∃ arrowObservation : Formats.Arrow.TimestampBatch.Observation,
      ∃ tz,
        Formats.Arrow.TimestampStream.read limits.ipc arrowWire =
            .ok ⟨arrowObservation.binding, [arrowObservation.slots]⟩ ∧
          observeTimestampColumnAtToArrowObservation policy index observation = .ok arrowObservation ∧
          ∃ observed : TimestampColumnObservation,
            (match Formats.Feather.V1.Physical.readFile framing with
            | .ok columns => observeTimestampColumnAt policy index columns
            | .error _ => .error (.missingColumn index)) = .ok observed ∧
            observed.name = arrowObservation.binding.name ∧
            arrowObservation.binding.nullable = true ∧
            toArrowMetadata observed.metadata = .ok arrowObservation.binding.metadata ∧
            Arrow.checkInstantMetadata policy arrowObservation.binding.metadata = .ok tz ∧
            observed.cells = arrowObservation.slots.map
              (Option.map fun ticks => (⟨ticks.denote.ticks⟩ : Instant)) :=
  Proofs.Formats.TimeSeriesTimestamp.featherV1_emitTimestampColumnAtToArrowIpc_readback
    wire h

end FeatherV1

/-! ## SQLite laws -/

namespace Sqlite

/-- SQL NULL always reports `.nullCell` under every SQLite timestamp profile. -/
theorem decodeCell_null (profile : Profile) :
    decodeCell profile .null = .error .nullCell := rfl

/-- Exact characterization of decoding under `.unixSecondsInt64`: only actual
`SqlValue.integer` cells succeed. -/
theorem decodeCell_unixSeconds_eq_ok_iff {cell : SqlValue} {instant : Instant} :
    decodeCell .unixSecondsInt64 cell = .ok instant ↔
      ∃ payload : Int64, cell = .integer payload ∧
        (Ticks.ofInt64 .utcInstant .second payload).denote = instant :=
  Proofs.Formats.TimeSeriesTimestamp.sqlite_decodeCell_unixSeconds_eq_ok_iff

/-- Round-trip: encoding then decoding under `.unixSecondsInt64` recovers `Instant`. -/
theorem decodeCell_unixSeconds_encodeCell {instant : Instant} {cell : SqlValue}
    (h : encodeCell .unixSecondsInt64 instant = .ok cell) :
    decodeCell .unixSecondsInt64 cell = .ok instant :=
  Proofs.Formats.TimeSeriesTimestamp.sqlite_decodeCell_unixSeconds_encodeCell h

/-- Round-trip: decoding then re-encoding under `.unixSecondsInt64` recovers the `SqlValue`. -/
theorem encodeCell_unixSeconds_decodeCell {cell : SqlValue} {instant : Instant}
    (h : decodeCell .unixSecondsInt64 cell = .ok instant) :
    encodeCell .unixSecondsInt64 instant = .ok cell :=
  Proofs.Formats.TimeSeriesTimestamp.sqlite_encodeCell_unixSeconds_decodeCell h

/-- Exact representability under `.unixSecondsInt64`: whole-second alignment and INT64 bounds. -/
theorem encodeCell_unixSeconds_succeeds_iff (instant : Instant) :
    (∃ cell, encodeCell .unixSecondsInt64 instant = .ok cell) ↔
      instant.ticks % 1000000000 = 0 ∧
        Int64.minValue.toInt ≤ instant.ticks / 1000000000 ∧
        instant.ticks / 1000000000 ≤ Int64.maxValue.toInt :=
  Proofs.Formats.TimeSeriesTimestamp.sqlite_encodeCell_unixSeconds_succeeds_iff instant

/-- Decoding a valid Lean UTF-8 string stored via `Text.utf8` delegates directly
to `ISO8601.parse` and `OffsetDateTime.utcTicks`. -/
theorem decodeCell_iso8601_utf8 (unit : TickUnit) (s : String) :
    decodeCell (.iso8601Utf8Text unit) (.text (Text.utf8 s)) =
      match Formats.ISO8601.parse s with
      | .error err => .error (.sqliteIso8601 err)
      | .ok dt => .ok dt.utcTicks :=
  Proofs.Formats.TimeSeriesTimestamp.sqlite_decodeCell_iso8601_utf8 unit s

/-- Round-trip: encoding then decoding under `.iso8601Utf8Text unit` recovers the exact `Instant`. -/
theorem decodeCell_iso8601_encodeCell {unit : TickUnit} {instant : Instant} {cell : SqlValue}
    (h : encodeCell (.iso8601Utf8Text unit) instant = .ok cell) :
    decodeCell (.iso8601Utf8Text unit) cell = .ok instant :=
  Proofs.Formats.TimeSeriesTimestamp.sqlite_decodeCell_iso8601_encodeCell h

/-- Exact representability under `.iso8601Utf8Text .nanosecond`: UTC civil year in `0000–9999`. -/
theorem encodeCell_iso8601_nanos_succeeds_iff (instant : Instant) :
    (∃ cell, encodeCell (.iso8601Utf8Text .nanosecond) instant = .ok cell) ↔
      let year := (CivilTime.ofTicks instant).date.year
      0 ≤ year ∧ year < 10000 :=
  Proofs.Formats.TimeSeriesTimestamp.sqlite_encodeCell_iso8601_nanos_succeeds_iff instant

/-- Non-affinity witness: SQLite `INTEGER` affinity coerces numeric text `"1700000000"`
to `.integer 1700000000`, whereas `.unixSecondsInt64` checks actual storage classes
and rejects `.text` without applying affinity coercion. -/
theorem affinity_integer_coerces_but_profile_rejects :
    Affinity.integer.apply (.text (Text.utf8 "1700000000")) = .ok (.integer 1700000000) ∧
      decodeCell .unixSecondsInt64 (.text (Text.utf8 "1700000000")) =
        .error (.sqliteStorageClass .integer .text) :=
  ⟨rfl, rfl⟩

/-- `.unixSecondsInt64` rejects any `TEXT` cell regardless of whether its bytes look numeric. -/
theorem decodeCell_unixSeconds_rejects_text (t : SQLite.Relational.Text) :
    decodeCell .unixSecondsInt64 (.text t) = .error (.sqliteStorageClass .integer .text) := rfl

/-- `.iso8601Utf8Text` rejects any `INTEGER` cell without converting it to text. -/
theorem decodeCell_iso8601_rejects_integer (unit : TickUnit) (payload : Int64) :
    decodeCell (.iso8601Utf8Text unit) (.integer payload) =
      .error (.sqliteStorageClass .text .integer) := rfl

/-- Explicit SQL ordering: `.ordered` passes `requireOrdered`. -/
@[simp] theorem requireOrdered_ordered {Row : Type*} (rows : List Row) :
    requireOrdered (.ordered rows) = .ok rows := rfl

/-- Explicit SQL ordering: unordered bags (multisets) are rejected. -/
@[simp] theorem requireOrdered_bag {Row : Type*} (rows : Multiset Row) :
    requireOrdered (.bag rows) = .error .unorderedBag := rfl

/-- Explicit SQL ordering: unordered relations (sets) are rejected. -/
@[simp] theorem requireOrdered_relation {Row : Type*} (rows : Set Row) :
    requireOrdered (.relation rows) = .error .unorderedRelation := rfl

/-- Ordered SQL column decoding preserves row count. -/
theorem decodeOrderedColumn_length {Row : Type*} {profile : Profile}
    {extract : Row → SqlValue} {rows : List Row} {instants : List Instant}
    (h : decodeOrderedColumn profile extract (.ordered rows) = .ok instants) :
    instants.length = rows.length :=
  Proofs.Formats.TimeSeriesTimestamp.sqlite_decodeOrderedColumn_length h

/-- Ordered SQL column decoding preserves exact row order and repeated timestamps. -/
theorem decodeOrderedColumn_getElem {Row : Type*} {profile : Profile}
    {extract : Row → SqlValue} {rows : List Row} {instants : List Instant}
    (h : decodeOrderedColumn profile extract (.ordered rows) = .ok instants) :
    ∀ (i : Nat) (hi : i < rows.length),
      decodeCell profile (extract rows[i]) =
        .ok (instants[i]'(by rw [decodeOrderedColumn_length h]; exact hi)) :=
  Proofs.Formats.TimeSeriesTimestamp.sqlite_decodeOrderedColumn_getElem h

end Sqlite

/-! ## Unified FormatProfile and `FormatRelation` laws -/

namespace FormatProfile

/-- Uniform round-trip across Parquet, Arrow / Feather V2, Feather V1, and SQLite. -/
theorem decodeCell_encodeCell {profile : FormatProfile} {instant : Instant}
    {cell : profile.Cell} (h : profile.encodeCell instant = .ok cell) :
    profile.decodeCell cell = .ok instant :=
  Proofs.Formats.TimeSeriesTimestamp.formatProfile_decodeCell_encodeCell h

/-- The `Option` and `Except` cell decoders agree identically on successful cells. -/
theorem decodeCell?_eq_some_iff {profile : FormatProfile} {cell : profile.Cell}
    {instant : Instant} :
    profile.decodeCell? cell = some instant ↔ profile.decodeCell cell = .ok instant := by
  unfold decodeCell?
  cases profile.decodeCell cell <;> simp [Except.toOption]

end FormatProfile

/-- Admitted tables form a subrelation of the underlying byte-to-table relation. -/
theorem admittedRelation_le {Table Error Target : Type*}
    (base : FormatRelation Table) (decode : Table → Except Error Target) :
    admittedRelation base decode ≤ base :=
  fun _ _ valid => valid.1

/-- Any valid source table whose logical decoding succeeds witnesses `decodedRelation`. -/
theorem decodedRelation_witness {Table Error Target : Type*}
    {base : FormatRelation Table} {decode : Table → Except Error Target}
    {bytes : Silmaril.Formats.Bytes} {source : Table} {target : Target}
    (hbase : base bytes source) (hdec : decode source = .ok target) :
    decodedRelation base decode bytes target :=
  ⟨source, hbase, hdec⟩

/-- `decodeHom` preserves the byte-to-table relation into its decoded image. -/
theorem decodeHom_preserves.{u} {Table Error Target : Type u}
    {base : FormatRelation Table} {decode : Table → Except Error Target}
    {bytes : Silmaril.Formats.Bytes} {source : Table}
    (hbase : base bytes source) :
    FormatRelation.image decode base bytes ((decodeHom base decode).toFun source) :=
  (decodeHom base decode).preserves bytes source hbase

end Silmaril.Formats.TimeSeriesTimestamp
