module

public import Silmaril.Formats.TimeSeriesTimestamp.Defs
public import Silmaril.Formats.Arrow.TimestampStream.Thms
public import Silmaril.Formats.Arrow.TimestampStream.Writer.Thms
import Silmaril.Formats.Arrow.TimestampBatch.Thms
import Silmaril.Formats.ColumnarTimestamp.Thms
import Silmaril.Formats.DatetimeInterop.Thms
import Silmaril.Formats.Feather.V1.Physical.Thms
import Silmaril.Formats.ISO8601.UTCText.Thms
import Silmaril.Numeric.Timestamp.Thms

/-! Proofs for `Silmaril.Formats.TimeSeriesTimestamp.Thms`. -/

public section

namespace Silmaril.Proofs.Formats.TimeSeriesTimestamp

open Silmaril.Numeric.Timestamp
open Silmaril.Numeric.UnixRepresentation (CivilTime)
open Silmaril.Formats.ColumnarTimestamp (LocalDateTime)
open Silmaril.Formats.TimeSeriesTimestamp
open Silmaril.Relational
open Silmaril.SQLite.Relational (SqlValue Text)

private theorem instant_denote (instant : Instant) : instant.denote = instant := by
  cases instant
  simp [Ticks.denote, TickUnit.nanosecondsPerTick]

/-! ## Column helpers -/

theorem decodeColumnAux_length {Cell : Type*} {decode : Cell → Except DecodeError Instant}
    {start : Nat} {cells : List Cell} {instants : List Instant}
    (h : decodeColumnAux decode start cells = .ok instants) :
    instants.length = cells.length := by
  induction cells generalizing start instants with
  | nil =>
    simp [decodeColumnAux] at h
    subst h; rfl
  | cons cell rest ih =>
    simp only [decodeColumnAux, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    cases hd : decode cell with
    | error e => simp [hd, Except.mapError] at h
    | ok inst =>
      simp only [hd, Except.mapError] at h
      cases ht : decodeColumnAux decode (start + 1) rest with
      | error e => simp [ht] at h
      | ok tail =>
        simp only [ht, Except.ok.injEq] at h
        subst h
        simp [ih ht]

theorem decodeColumnAux_getElem {Cell : Type*} {decode : Cell → Except DecodeError Instant}
    {start : Nat} {cells : List Cell} {instants : List Instant}
    (h : decodeColumnAux decode start cells = .ok instants) :
    ∀ (i : Nat) (hi : i < cells.length),
      decode cells[i] = .ok (instants[i]'(by rw [decodeColumnAux_length h]; exact hi)) := by
  induction cells generalizing start instants with
  | nil => intro i hi; cases hi
  | cons cell rest ih =>
    simp only [decodeColumnAux, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    cases hd : decode cell with
    | error e => simp [hd, Except.mapError] at h
    | ok inst =>
      simp only [hd, Except.mapError] at h
      cases ht : decodeColumnAux decode (start + 1) rest with
      | error e => simp [ht] at h
      | ok tail =>
        simp only [ht, Except.ok.injEq] at h
        subst h
        intro i hi
        cases i with
        | zero => exact hd
        | succ j => exact ih ht j (Nat.lt_of_succ_lt_succ hi)

theorem decodeColumnAux_toOption {Cell : Type*} (decode : Cell → Except DecodeError Instant)
    (start : Nat) (cells : List Cell) :
    (decodeColumnAux decode start cells).toOption =
      decodeColumn? (fun c => (decode c).toOption) cells := by
  unfold decodeColumn?
  induction cells generalizing start with
  | nil => rfl
  | cons cell rest ih =>
    simp only [decodeColumnAux, List.mapM_cons, Bind.bind, Except.bind, Pure.pure, Except.pure]
    cases hd : decode cell with
    | error e => simp [Except.mapError, Except.toOption]
    | ok inst =>
      simp only [Except.mapError, Except.toOption]
      specialize ih (start + 1)
      cases ht : decodeColumnAux decode (start + 1) rest with
      | error e =>
        simp only [ht, Except.toOption] at ih ⊢
        rw [← ih]
        rfl
      | ok tail =>
        simp only [ht, Except.toOption] at ih ⊢
        rw [← ih]
        rfl

theorem decodeAlignedColumn_ofRows {I Kind : Type*} {kind : I → Kind} {Cell : Kind → Type*}
    (table : Relational.Table kind Cell) (timeCol : I)
    (decode : Cell (kind timeCol) → Except DecodeError Instant) :
    decodeAlignedColumn (AlignedColumns.ofRows table) timeCol decode =
      decodeTableColumn table timeCol decode := by
  unfold decodeAlignedColumn decodeTableColumn decodeColumn AlignedColumns.ofRows
  suffices ∀ start, decodeColumnAux decode start (table.map fun row => row timeCol) =
      decodeColumnAux (fun row => decode (row timeCol)) start table from this 0
  intro start
  induction table generalizing start with
  | nil => rfl
  | cons row rest ih =>
    simp only [List.map_cons, decodeColumnAux, Bind.bind, Except.bind, Pure.pure, Except.pure]
    cases decode (row timeCol) with
    | error e => rfl
    | ok inst =>
      simp only [Except.mapError]
      rw [ih (start + 1)]

theorem decodeAlignedColumn?_ofRows {I Kind : Type*} {kind : I → Kind} {Cell : Kind → Type*}
    (table : Relational.Table kind Cell) (timeCol : I)
    (decode : Cell (kind timeCol) → Option Instant) :
    decodeAlignedColumn? (AlignedColumns.ofRows table) timeCol decode =
      decodeTableColumn? table timeCol decode := by
  unfold decodeAlignedColumn? decodeTableColumn? decodeColumn? AlignedColumns.ofRows
  induction table with
  | nil => rfl
  | cons row rest ih =>
    simp only [List.map_cons, List.mapM_cons, Bind.bind, Option.bind, Pure.pure]
    cases decode (row timeCol) with
    | none => rfl
    | some inst => simp [ih]

/-! ## Parquet laws -/

theorem parquet_encodeInt64_eq_ok_iff {descriptor : Parquet.Descriptor}
    {instant : Instant} {payload : Int64} :
    Parquet.encodeInt64 descriptor instant = .ok payload ↔
      descriptor.isAdjustedToUTC = true ∧
        Silmaril.Formats.DatetimeInterop.decode descriptor.unit payload = instant := by
  unfold Parquet.encodeInt64
  cases h : descriptor.isAdjustedToUTC
  · simp
  · simp only [↓reduceIte, true_and]
    cases he : Silmaril.Formats.DatetimeInterop.encode descriptor.unit instant with
    | error e =>
      simp only [Except.mapError, reduceCtorEq, false_iff]
      intro hdec
      have hok := Silmaril.Formats.DatetimeInterop.encode_eq_ok_iff.mpr hdec
      rw [he] at hok
      cases hok
    | ok p =>
      simp only [Except.mapError, Except.ok.injEq]
      constructor
      · intro hp
        subst hp
        exact Silmaril.Formats.DatetimeInterop.encode_eq_ok_iff.mp he
      · intro hdec
        have hok := Silmaril.Formats.DatetimeInterop.encode_eq_ok_iff.mpr hdec
        rw [he] at hok
        exact Except.ok.inj hok

theorem parquet_decodeCell_encodeCell {descriptor : Parquet.Descriptor}
    {instant : Instant} {cell : Option Int64}
    (h : Parquet.encodeCell descriptor instant = .ok cell) :
    Parquet.decodeCell descriptor cell = .ok instant := by
  unfold Parquet.encodeCell at h
  cases he : Parquet.encodeInt64 descriptor instant with
  | error e => simp [he, Except.map] at h
  | ok payload =>
    simp only [he, Except.map, Except.ok.injEq] at h
    subst h
    obtain ⟨hadj, hdec⟩ := parquet_encodeInt64_eq_ok_iff.mp he
    simp [Parquet.decodeCell, hadj, hdec]

theorem parquet_encodeCell_decodeCell {descriptor : Parquet.Descriptor}
    {cell : Option Int64} {instant : Instant}
    (h : Parquet.decodeCell descriptor cell = .ok instant) :
    Parquet.encodeCell descriptor instant = .ok cell := by
  unfold Parquet.decodeCell at h
  cases hadj : descriptor.isAdjustedToUTC
  · simp [hadj] at h
  · simp only [hadj, ↓reduceIte] at h
    cases cell with
    | none => simp at h
    | some payload =>
      simp only [Except.ok.injEq] at h
      have he : Parquet.encodeInt64 descriptor instant = .ok payload :=
        parquet_encodeInt64_eq_ok_iff.mpr ⟨hadj, h⟩
      simp [Parquet.encodeCell, he, Except.map]

theorem parquet_encodeCell_succeeds_iff (descriptor : Parquet.Descriptor) (instant : Instant) :
    (∃ cell, Parquet.encodeCell descriptor instant = .ok cell) ↔
      descriptor.isAdjustedToUTC = true ∧
        let scale := descriptor.unit.tickUnit.nanosecondsPerTick
        instant.ticks % scale = 0 ∧
          Int64.minValue.toInt ≤ instant.ticks / scale ∧
          instant.ticks / scale ≤ Int64.maxValue.toInt := by
  unfold Parquet.encodeCell Parquet.encodeInt64
  cases hadj : descriptor.isAdjustedToUTC
  · simp [Except.map]
  · simp only [↓reduceIte, true_and]
    rw [← Silmaril.Formats.DatetimeInterop.encode_succeeds_iff descriptor.unit instant]
    constructor
    · rintro ⟨cell, hc⟩
      cases he : Silmaril.Formats.DatetimeInterop.encode descriptor.unit instant with
      | error e => simp [he, Except.mapError, Except.map] at hc
      | ok p => exact ⟨p, rfl⟩
    · rintro ⟨p, hp⟩
      exact ⟨some p, by simp [hp, Except.mapError, Except.map]⟩

theorem parquet_encodeInt64_precisionLoss_iff {descriptor : Parquet.Descriptor}
    (hadj : descriptor.isAdjustedToUTC = true) (instant : Instant) :
    Parquet.encodeInt64 descriptor instant = .error (.conversion .precisionLoss) ↔
      instant.ticks % descriptor.unit.tickUnit.nanosecondsPerTick ≠ 0 := by
  have h1 := Silmaril.Formats.ColumnarTimestamp.toInt64_eq_precisionLoss_iff
    (target := descriptor.unit.tickUnit) instant
  rw [instant_denote] at h1
  unfold Parquet.encodeInt64
  rw [hadj]
  simp only [↓reduceIte]
  change (Except.mapError EncodeError.conversion
    (instant.toInt64 descriptor.unit.tickUnit) = .error (.conversion .precisionLoss)) ↔ _
  rw [← h1]
  cases instant.toInt64 descriptor.unit.tickUnit with
  | ok p => simp [Except.mapError]
  | error e => simp [Except.mapError]

theorem parquet_encodeInt64_outOfRange_iff {descriptor : Parquet.Descriptor}
    (hadj : descriptor.isAdjustedToUTC = true) (instant : Instant) :
    let scale := descriptor.unit.tickUnit.nanosecondsPerTick
    Parquet.encodeInt64 descriptor instant = .error (.conversion .outOfRange) ↔
      instant.ticks % scale = 0 ∧
        ¬ (Int64.minValue.toInt ≤ instant.ticks / scale ∧
           instant.ticks / scale ≤ Int64.maxValue.toInt) := by
  have h1 := Silmaril.Formats.ColumnarTimestamp.toInt64_eq_outOfRange_iff
    (target := descriptor.unit.tickUnit) instant
  simp only [instant_denote] at h1
  unfold Parquet.encodeInt64
  rw [hadj]
  simp only [↓reduceIte]
  change (Except.mapError EncodeError.conversion
    (instant.toInt64 descriptor.unit.tickUnit) = .error (.conversion .outOfRange)) ↔ _
  rw [← h1]
  cases instant.toInt64 descriptor.unit.tickUnit with
  | ok p => simp [Except.mapError]
  | error e => simp [Except.mapError]

theorem parquet_decodeTicks_ofInt64 (descriptor : Parquet.Descriptor) (payload : Int64) :
    Parquet.decodeTicks descriptor (some (descriptor.decode payload)) =
      Parquet.decodeCell descriptor (some payload) := by
  unfold Parquet.decodeTicks Parquet.decodeCell
  cases hadj : descriptor.isAdjustedToUTC
  · rfl
  · simp [Silmaril.Formats.DatetimeInterop.decode, Silmaril.Formats.DatetimeInterop.metadata,
      Silmaril.Formats.ColumnarTimestamp.Parquet.Metadata.decode, Ticks.denote, Ticks.ofInt64]
    rfl

theorem parquet_decodeLocalDateTime_toTicks? {descriptor : Parquet.Descriptor}
    {cell : Option Int64} {dt : LocalDateTime}
    (h : Parquet.decodeLocalDateTime descriptor cell = .ok dt) :
    ∃ localTicks, Parquet.decodeLocalCell descriptor cell = .ok localTicks ∧
      dt.toTicks? = some localTicks := by
  unfold Parquet.decodeLocalDateTime at h
  cases hl : Parquet.decodeLocalCell descriptor cell with
  | error e => simp [hl, Except.map] at h
  | ok localTicks =>
    simp only [hl, Except.map, Except.ok.injEq] at h
    subst h
    refine ⟨localTicks, rfl, ?_⟩
    simpa [Ticks.denote, TickUnit.nanosecondsPerTick] using
      Silmaril.Formats.ColumnarTimestamp.LocalDateTime.toTicks?_ofTicks localTicks

/-! ## Arrow / Feather V2 laws -/

theorem arrow_decodeCell_utcOnly_rejects {unit : TickUnit} {tz : String}
    (hne : tz ≠ "") (hutc : tz ≠ "UTC") (cell : Option Int64) :
    Arrow.decodeCell .utcOnly ⟨unit, some tz⟩ cell = .error (.unsupportedTimezone tz) := by
  have h1 : (tz != "") = true := bne_iff_ne.mpr hne
  have h2 : (tz == "UTC") = false := beq_false_of_ne hutc
  simp [Arrow.decodeCell, Arrow.checkInstantMetadata,
    Silmaril.Formats.ColumnarTimestamp.Arrow.Metadata.timezoneAnnotation,
    Option.filter_some, h1, h2, Bind.bind, Except.bind]

theorem arrow_decodeCell_anyNonEmpty_zone_invariant {unit : TickUnit} {tz₁ tz₂ : String}
    (h₁ : tz₁ ≠ "") (h₂ : tz₂ ≠ "") (cell : Option Int64) :
    Arrow.decodeCell .anyNonEmpty ⟨unit, some tz₁⟩ cell =
      Arrow.decodeCell .anyNonEmpty ⟨unit, some tz₂⟩ cell := by
  have hb₁ : (tz₁ != "") = true := bne_iff_ne.mpr h₁
  have hb₂ : (tz₂ != "") = true := bne_iff_ne.mpr h₂
  simp [Arrow.decodeCell, Arrow.checkInstantMetadata,
    Silmaril.Formats.ColumnarTimestamp.Arrow.Metadata.timezoneAnnotation,
    Option.filter_some, hb₁, hb₂, Bind.bind, Except.bind]

theorem arrow_checkInstant_iff_checkEncode (policy : TimezonePolicy) (metadata : Arrow.Metadata)
    (tz : String) :
    Arrow.checkInstantMetadata policy metadata = .ok tz ↔
      Arrow.checkEncodeMetadata policy metadata = .ok tz := by
  unfold Arrow.checkInstantMetadata Arrow.checkEncodeMetadata
  cases metadata.timezoneAnnotation with
  | none => simp
  | some s =>
    cases policy with
    | anyNonEmpty => simp
    | utcOnly =>
      by_cases h : (s == "UTC") = true <;> simp [h]

theorem arrow_encodeInt64_eq_ok_iff {policy : TimezonePolicy} {metadata : Arrow.Metadata}
    {instant : Instant} {payload : Int64} :
    Arrow.encodeInt64 policy metadata instant = .ok payload ↔
      (∃ tz, Arrow.checkInstantMetadata policy metadata = .ok tz) ∧
        (Ticks.ofInt64 .utcInstant metadata.unit payload).denote = instant := by
  unfold Arrow.encodeInt64
  simp only [Bind.bind, Except.bind]
  cases hc : Arrow.checkEncodeMetadata policy metadata with
  | error e =>
    simp only [reduceCtorEq, false_iff]
    rintro ⟨⟨tz, htz⟩, _⟩
    have := (arrow_checkInstant_iff_checkEncode policy metadata tz).mp htz
    rw [hc] at this
    cases this
  | ok tz =>
    have htz : Arrow.checkInstantMetadata policy metadata = .ok tz :=
      (arrow_checkInstant_iff_checkEncode policy metadata tz).mpr hc
    constructor
    · intro h
      refine ⟨⟨tz, htz⟩, ?_⟩
      cases ht : instant.toInt64 metadata.unit with
      | error e => simp [ht, Except.mapError] at h
      | ok p =>
        simp only [ht, Except.mapError, Except.ok.injEq] at h
        subst h
        have hden := Ticks.toInt64_eq_ok_iff.mp ht
        rw [instant_denote] at hden
        exact hden.symm
    · rintro ⟨_, hdec⟩
      have ht : instant.toInt64 metadata.unit = .ok payload := by
        apply Ticks.toInt64_eq_ok_iff.mpr
        rw [instant_denote]
        exact hdec.symm
      simp [ht, Except.mapError]

theorem arrow_decodeCell_encodeCell {policy : TimezonePolicy} {metadata : Arrow.Metadata}
    {instant : Instant} {cell : Option Int64}
    (h : Arrow.encodeCell policy metadata instant = .ok cell) :
    Arrow.decodeCell policy metadata cell = .ok instant := by
  unfold Arrow.encodeCell at h
  cases he : Arrow.encodeInt64 policy metadata instant with
  | error e => simp [he, Except.map] at h
  | ok payload =>
    simp only [he, Except.map, Except.ok.injEq] at h
    subst h
    obtain ⟨⟨tz, htz⟩, hdec⟩ := arrow_encodeInt64_eq_ok_iff.mp he
    simp [Arrow.decodeCell, htz, hdec, Bind.bind, Except.bind]

theorem arrow_encodeCell_decodeCell {policy : TimezonePolicy} {metadata : Arrow.Metadata}
    {cell : Option Int64} {instant : Instant}
    (h : Arrow.decodeCell policy metadata cell = .ok instant) :
    Arrow.encodeCell policy metadata instant = .ok cell := by
  unfold Arrow.decodeCell at h
  simp only [Bind.bind, Except.bind] at h
  cases hc : Arrow.checkInstantMetadata policy metadata with
  | error e => simp [hc] at h
  | ok tz =>
    simp only [hc] at h
    cases cell with
    | none => simp at h
    | some payload =>
      simp only [Except.ok.injEq] at h
      have he : Arrow.encodeInt64 policy metadata instant = .ok payload :=
        arrow_encodeInt64_eq_ok_iff.mpr ⟨⟨tz, hc⟩, h⟩
      simp [Arrow.encodeCell, he, Except.map]

theorem arrow_encodeCell_succeeds_iff (policy : TimezonePolicy) (metadata : Arrow.Metadata)
    (instant : Instant) :
    (∃ cell, Arrow.encodeCell policy metadata instant = .ok cell) ↔
      (∃ tz, Arrow.checkInstantMetadata policy metadata = .ok tz) ∧
        let scale := metadata.unit.nanosecondsPerTick
        instant.ticks % scale = 0 ∧
          Int64.minValue.toInt ≤ instant.ticks / scale ∧
          instant.ticks / scale ≤ Int64.maxValue.toInt := by
  constructor
  · rintro ⟨cell, hcell⟩
    unfold Arrow.encodeCell at hcell
    cases he : Arrow.encodeInt64 policy metadata instant with
    | error e => simp [he, Except.map] at hcell
    | ok payload =>
      obtain ⟨htz, hdec⟩ := arrow_encodeInt64_eq_ok_iff.mp he
      refine ⟨htz, ?_⟩
      dsimp only
      have ht : instant.ticks = payload.toInt * metadata.unit.nanosecondsPerTick := by
        simpa [Ticks.denote, Ticks.ofInt64] using (congrArg Ticks.ticks hdec).symm
      have hpos : (0 : Int) < metadata.unit.nanosecondsPerTick := by
        cases metadata.unit <;> decide
      have hmod : instant.ticks % metadata.unit.nanosecondsPerTick = 0 := by
        rw [ht]; exact Int.mul_emod_left _ _
      have hdiv : instant.ticks / metadata.unit.nanosecondsPerTick = payload.toInt := by
        rw [ht]; exact Int.mul_ediv_cancel _ (Int.ne_of_gt hpos)
      rw [hdiv]
      exact ⟨hmod, Int64.le_toInt payload, Int64.toInt_le payload⟩
  · rintro ⟨⟨tz, htz⟩, hmod, hlo, hhi⟩
    let payload : Int64 := Int64.ofIntLE (instant.ticks / metadata.unit.nanosecondsPerTick) hlo hhi
    have hto : payload.toInt = instant.ticks / metadata.unit.nanosecondsPerTick :=
      Int64.toInt_ofIntLE
    have hdec : (Ticks.ofInt64 .utcInstant metadata.unit payload).denote = instant := by
      cases instant with
      | mk ticks =>
        apply congrArg Ticks.mk
        change payload.toInt * metadata.unit.nanosecondsPerTick = ticks
        rw [hto, Int.mul_comm]
        have := Int.mul_ediv_add_emod ticks metadata.unit.nanosecondsPerTick
        rw [hmod, Int.add_zero] at this
        exact this
    have he : Arrow.encodeInt64 policy metadata instant = .ok payload :=
      arrow_encodeInt64_eq_ok_iff.mpr ⟨⟨tz, htz⟩, hdec⟩
    exact ⟨some payload, by simp [Arrow.encodeCell, he, Except.map]⟩

theorem arrow_decodeCell_toParquet {policy : TimezonePolicy} {metadata : Arrow.Metadata}
    {unit : Silmaril.Formats.ColumnarTimestamp.Parquet.TimeUnit} {input output : Int64} {tz : String}
    (htz : Arrow.checkInstantMetadata policy metadata = .ok tz)
    (hconv : metadata.toParquet unit input = .ok output) :
    Parquet.decodeCell (metadata.parquet unit) (some output) =
      Arrow.decodeCell policy metadata (some input) := by
  have hannot : metadata.timezoneAnnotation.isSome = true := by
    unfold Arrow.checkInstantMetadata at htz
    cases ha : metadata.timezoneAnnotation with
    | none => simp [ha] at htz
    | some _ => rfl
  have heq := (Silmaril.Formats.ColumnarTimestamp.Arrow.Metadata.toParquet_eq_ok_iff
    metadata unit).mp hconv
  simp only [Parquet.decodeCell, Silmaril.Formats.ColumnarTimestamp.Arrow.Metadata.parquet,
    hannot, ↓reduceIte, Arrow.decodeCell, htz, Bind.bind, Except.bind, Except.ok.injEq]
  apply congrArg Ticks.mk
  simpa [Silmaril.Formats.DatetimeInterop.decode, Silmaril.Formats.DatetimeInterop.metadata,
    Silmaril.Formats.ColumnarTimestamp.Parquet.Metadata.decode,
    Silmaril.Formats.ColumnarTimestamp.Arrow.Metadata.decode,
    Silmaril.Formats.ColumnarTimestamp.Arrow.Metadata.parquet,
    Ticks.denote, Ticks.ofInt64] using heq.symm

theorem arrow_decodeCell_ofParquet {policy : TimezonePolicy}
    {unit : Silmaril.Formats.ColumnarTimestamp.Parquet.TimeUnit} {target : TickUnit}
    {input output : Int64}
    (hconv : (Parquet.utc unit).toArrow target input = .ok output) :
    Arrow.decodeCell policy ((Parquet.utc unit).arrow target) (some output) =
      Parquet.decodeCell (Parquet.utc unit) (some input) := by
  have htz : Arrow.checkInstantMetadata policy ((Parquet.utc unit).arrow target) = .ok "UTC" := by
    cases policy <;> rfl
  have heq := (Silmaril.Formats.ColumnarTimestamp.Parquet.Metadata.toArrow_eq_ok_iff
    (Parquet.utc unit) target).mp hconv
  unfold Arrow.decodeCell
  rw [htz]
  simp only [Bind.bind, Except.bind, Parquet.decodeCell, Parquet.utc,
    Silmaril.Formats.DatetimeInterop.metadata, ↓reduceIte, Except.ok.injEq]
  apply congrArg Ticks.mk
  simpa [Parquet.utc, Silmaril.Formats.DatetimeInterop.decode,
    Silmaril.Formats.DatetimeInterop.metadata,
    Silmaril.Formats.ColumnarTimestamp.Parquet.Metadata.decode,
    Silmaril.Formats.ColumnarTimestamp.Arrow.Metadata.decode,
    Silmaril.Formats.ColumnarTimestamp.Parquet.Metadata.arrow,
    Ticks.denote, Ticks.ofInt64] using heq.symm

theorem arrow_decodeBindingCell_ofInt64 (policy : TimezonePolicy)
    (binding : Silmaril.Formats.Arrow.TimestampBatch.Binding) (payload : Int64) :
    Arrow.decodeBindingCell policy binding (some (binding.metadata.decode payload)) =
      Arrow.decodeCell policy binding.metadata (some payload) := by
  unfold Arrow.decodeBindingCell Arrow.decodeCell
  simp only [Bind.bind, Except.bind]
  cases Arrow.checkInstantMetadata policy binding.metadata with
  | error e => rfl
  | ok tz =>
    simp [Silmaril.Formats.ColumnarTimestamp.Arrow.Metadata.decode, Ticks.denote, Ticks.ofInt64]

theorem arrow_decodeLocalDateTime_toTicks? {metadata : Arrow.Metadata}
    {cell : Option Int64} {dt : LocalDateTime}
    (h : Arrow.decodeLocalDateTime metadata cell = .ok dt) :
    ∃ localTicks, Arrow.decodeLocalCell metadata cell = .ok localTicks ∧
      dt.toTicks? = some localTicks := by
  unfold Arrow.decodeLocalDateTime at h
  cases hl : Arrow.decodeLocalCell metadata cell with
  | error e => simp [hl, Except.map] at h
  | ok localTicks =>
    simp only [hl, Except.map, Except.ok.injEq] at h
    subst h
    refine ⟨localTicks, rfl, ?_⟩
    simpa [Ticks.denote, TickUnit.nanosecondsPerTick] using
      Silmaril.Formats.ColumnarTimestamp.LocalDateTime.toTicks?_ofTicks localTicks

/-! ## Feather V1 laws -/

theorem featherV1_toArrow_iff_toEncode (temporal : FeatherV1.Temporal) (metadata : Arrow.Metadata) :
    FeatherV1.toArrowMetadata temporal = .ok metadata ↔
      FeatherV1.toEncodeArrowMetadata temporal = .ok metadata := by
  unfold FeatherV1.toArrowMetadata FeatherV1.toEncodeArrowMetadata
  cases temporal with
  | timestamp unitCode tz =>
    cases h : FeatherV1.tickUnit? unitCode <;> simp [h]
  | date => simp
  | time _ => simp

theorem featherV1_decodeCell_noZone {policy : TimezonePolicy} {unitCode : Nat}
    (hu : unitCode ≤ 3) (cell : Option FeatherV1.Scalar) :
    FeatherV1.decodeCell policy (.timestamp unitCode "") cell = .error .wallClockNotInstant := by
  have hunit : ∃ u, FeatherV1.tickUnit? unitCode = some u := by
    match unitCode with
    | 0 => exact ⟨.second, rfl⟩
    | 1 => exact ⟨.millisecond, rfl⟩
    | 2 => exact ⟨.microsecond, rfl⟩
    | 3 => exact ⟨.nanosecond, rfl⟩
    | n + 4 => omega
  obtain ⟨u, htu⟩ := hunit
  simp [FeatherV1.decodeCell, FeatherV1.toArrowMetadata, htu, Arrow.checkInstantMetadata,
    Silmaril.Formats.ColumnarTimestamp.Arrow.Metadata.timezoneAnnotation, Bind.bind, Except.bind]

theorem featherV1_decodeCell_matches_arrow {policy : TimezonePolicy} {temporal : FeatherV1.Temporal}
    {metadata : Arrow.Metadata} (hm : FeatherV1.toArrowMetadata temporal = .ok metadata)
    (payload : Option Int64) :
    FeatherV1.decodeCell policy temporal (payload.map .int64) =
      Arrow.decodeCell policy metadata payload := by
  unfold FeatherV1.decodeCell Arrow.decodeCell
  simp only [hm, Bind.bind, Except.bind]
  cases Arrow.checkInstantMetadata policy metadata with
  | error e => rfl
  | ok tz =>
    cases payload <;> rfl

theorem featherV1_decodeCell_encodeCell {policy : TimezonePolicy} {temporal : FeatherV1.Temporal}
    {instant : Instant} {cell : Option FeatherV1.Scalar}
    (h : FeatherV1.encodeCell policy temporal instant = .ok cell) :
    FeatherV1.decodeCell policy temporal cell = .ok instant := by
  unfold FeatherV1.encodeCell at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  cases hm : FeatherV1.toEncodeArrowMetadata temporal with
  | error e => simp [hm] at h
  | ok metadata =>
    simp only [hm] at h
    cases hp : Arrow.encodeInt64 policy metadata instant with
    | error e => simp [hp] at h
    | ok payload =>
      simp only [hp, Except.ok.injEq] at h
      subst h
      have hmd : FeatherV1.toArrowMetadata temporal = .ok metadata :=
        (featherV1_toArrow_iff_toEncode temporal metadata).mpr hm
      have hcell : Arrow.encodeCell policy metadata instant = .ok (some payload) := by
        simp [Arrow.encodeCell, hp, Except.map]
      have hdec := arrow_decodeCell_encodeCell hcell
      have hmatch := featherV1_decodeCell_matches_arrow (policy := policy) hmd (some payload)
      simpa using hmatch.trans hdec

theorem featherV1_encodeCell_decodeCell {policy : TimezonePolicy} {temporal : FeatherV1.Temporal}
    {cell : Option FeatherV1.Scalar} {instant : Instant}
    (h : FeatherV1.decodeCell policy temporal cell = .ok instant) :
    FeatherV1.encodeCell policy temporal instant = .ok cell := by
  unfold FeatherV1.decodeCell at h
  simp only [Bind.bind, Except.bind] at h
  cases hm : FeatherV1.toArrowMetadata temporal with
  | error e => simp [hm] at h
  | ok metadata =>
    simp only [hm] at h
    cases hc : Arrow.checkInstantMetadata policy metadata with
    | error e => simp [hc] at h
    | ok tz =>
      simp only [hc] at h
      cases cell with
      | none => simp at h
      | some s =>
        cases s with
        | int64 payload =>
          simp only [Except.ok.injEq] at h
          have hme : FeatherV1.toEncodeArrowMetadata temporal = .ok metadata :=
            (featherV1_toArrow_iff_toEncode temporal metadata).mp hm
          have hp : Arrow.encodeInt64 policy metadata instant = .ok payload :=
            arrow_encodeInt64_eq_ok_iff.mpr ⟨⟨tz, hc⟩, h⟩
          simp [FeatherV1.encodeCell, hme, hp, Bind.bind, Except.bind, Pure.pure, Except.pure]
        | _ => simp at h

theorem featherV1_decodeLocalCell_zoned {unitCode : Nat} {tz : String}
    (hu : unitCode ≤ 3) (htz : tz ≠ "") (cell : Option FeatherV1.Scalar) :
    FeatherV1.decodeLocalCell (.timestamp unitCode tz) cell = .error .instantNotWallClock := by
  have hunit : ∃ u, FeatherV1.tickUnit? unitCode = some u := by
    match unitCode with
    | 0 => exact ⟨.second, rfl⟩
    | 1 => exact ⟨.millisecond, rfl⟩
    | 2 => exact ⟨.microsecond, rfl⟩
    | 3 => exact ⟨.nanosecond, rfl⟩
    | n + 4 => omega
  obtain ⟨u, htu⟩ := hunit
  have hne : (tz != "") = true := bne_iff_ne.mpr htz
  simp [FeatherV1.decodeLocalCell, htu, hne]

private theorem featherV1_observeTimestampCells_toOption {unit : TickUnit} :
    ∀ (start : Nat) (rawCells : List (Option FeatherV1.Scalar)),
      (FeatherV1.observeTimestampCells unit start rawCells).toOption =
        rawCells.mapM (fun
          | none => some none
          | some (.int64 payload) =>
              some (some (Ticks.ofInt64 .utcInstant unit payload).denote)
          | some _ => none)
  | start, [] => by
      simp [FeatherV1.observeTimestampCells, Except.toOption]
  | start, none :: rest => by
      cases hrest : FeatherV1.observeTimestampCells unit (start + 1) rest with
      | error err =>
          have hto := featherV1_observeTimestampCells_toOption (unit := unit) (start + 1) rest
          rw [hrest] at hto
          simp [Except.toOption] at hto
          simp [FeatherV1.observeTimestampCells, Except.toOption, hrest]
          rw [← hto]
          simp
      | ok tail =>
          have hto := featherV1_observeTimestampCells_toOption (unit := unit) (start + 1) rest
          rw [hrest] at hto
          simp [Except.toOption] at hto
          simp [FeatherV1.observeTimestampCells, Except.toOption, hrest]
          rw [← hto]
          simp
  | start, some scalar :: rest => by
      cases scalar with
      | int64 payload =>
          cases hrest : FeatherV1.observeTimestampCells unit (start + 1) rest with
          | error err =>
              have hto := featherV1_observeTimestampCells_toOption (unit := unit) (start + 1) rest
              rw [hrest] at hto
              simp [Except.toOption] at hto
              simp [FeatherV1.observeTimestampCells, Except.toOption, hrest]
              rw [← hto]
              simp
          | ok tail =>
              have hto := featherV1_observeTimestampCells_toOption (unit := unit) (start + 1) rest
              rw [hrest] at hto
              simp [Except.toOption] at hto
              simp [FeatherV1.observeTimestampCells, Except.toOption, hrest]
              rw [← hto]
              simp
      | int8 payload => simp [FeatherV1.observeTimestampCells, Except.toOption]
      | int16 payload => simp [FeatherV1.observeTimestampCells, Except.toOption]
      | int32 payload => simp [FeatherV1.observeTimestampCells, Except.toOption]
      | uint8 payload => simp [FeatherV1.observeTimestampCells, Except.toOption]
      | uint16 payload => simp [FeatherV1.observeTimestampCells, Except.toOption]
      | uint32 payload => simp [FeatherV1.observeTimestampCells, Except.toOption]
      | uint64 payload => simp [FeatherV1.observeTimestampCells, Except.toOption]
      | bool payload => simp [FeatherV1.observeTimestampCells, Except.toOption]
      | float32 payload => simp [FeatherV1.observeTimestampCells, Except.toOption]
      | float64 payload => simp [FeatherV1.observeTimestampCells, Except.toOption]

theorem featherV1_observeTimestampCells_eq_ok_iff {unit : TickUnit} {start : Nat}
    {rawCells : List (Option FeatherV1.Scalar)} {observed : List (Option Instant)} :
    FeatherV1.observeTimestampCells unit start rawCells = .ok observed ↔
      rawCells.mapM (fun
        | none => some none
        | some (.int64 payload) =>
            some (some (Ticks.ofInt64 .utcInstant unit payload).denote)
        | some _ => none) = some observed := by
  have hto := featherV1_observeTimestampCells_toOption (unit := unit) start rawCells
  constructor
  · intro h
    rw [h] at hto
    exact hto.symm
  · intro h
    have hsome : (FeatherV1.observeTimestampCells unit start rawCells).toOption = some observed :=
      hto.trans h
    cases hobs : FeatherV1.observeTimestampCells unit start rawCells with
    | error err =>
        simp [Except.toOption, hobs] at hsome
    | ok observed' =>
        simp [Except.toOption, hobs] at hsome
        cases hsome
        simp

theorem featherV1_observeTimestampColumn_sound {policy : TimezonePolicy}
    {column : Formats.Feather.V1.Physical.PhysicalColumn}
    {observed : FeatherV1.TimestampColumnObservation} :
    FeatherV1.observeTimestampColumn policy column = .ok observed →
      ∃ metadata tz rawCells,
        column.cells = .temporal observed.metadata rawCells ∧
        column.type = .int64 ∧
        observed.name = column.name ∧
        FeatherV1.toArrowMetadata observed.metadata = .ok metadata ∧
        Arrow.checkInstantMetadata policy metadata = .ok tz ∧
        rawCells.mapM (fun
          | none => some none
          | some (.int64 payload) =>
              some (some (Ticks.ofInt64 .utcInstant metadata.unit payload).denote)
          | some _ => none) = some observed.cells := by
  intro h
  cases observed with
  | mk name temporal cells =>
      cases hcells : column.cells with
      | fixed fixedCells =>
          simp [FeatherV1.observeTimestampColumn, hcells] at h
      | «variable» byteCells =>
          simp [FeatherV1.observeTimestampColumn, hcells] at h
      | category levels indices labels =>
          simp [FeatherV1.observeTimestampColumn, hcells] at h
      | temporal temporal' rawCells =>
          by_cases htype : column.type = .int64
          · cases hmd : FeatherV1.toArrowMetadata temporal' with
            | error err =>
                have herr : FeatherV1.observeTimestampColumn policy column = .error (.metadata err) := by
                  unfold FeatherV1.observeTimestampColumn
                  simp [hcells, htype, hmd]
                  rfl
                rw [herr] at h
                simp at h
            | ok metadata =>
                cases htz : Arrow.checkInstantMetadata policy metadata with
                | error err =>
                    have herr : FeatherV1.observeTimestampColumn policy column = .error (.metadata err) := by
                      simp [FeatherV1.observeTimestampColumn, hcells, htype, hmd, htz,
                        bind, Except.bind, Except.mapError]
                    rw [herr] at h
                    simp at h
                | ok tz =>
                    cases hcellsOk : FeatherV1.observeTimestampCells metadata.unit 0 rawCells with
                    | error err =>
                        have herr : FeatherV1.observeTimestampColumn policy column = .error err := by
                          simp [FeatherV1.observeTimestampColumn, hcells, htype, hmd, htz, hcellsOk,
                            bind, Except.bind, Except.mapError]
                        rw [herr] at h
                        simp at h
                    | ok cells' =>
                        have hEq :
                            (Except.ok (ε := FeatherV1.TimestampColumnError)
                              ({ name := column.name, metadata := temporal', cells := cells' } :
                                FeatherV1.TimestampColumnObservation)) =
                            (Except.ok (ε := FeatherV1.TimestampColumnError)
                              ({ name := name, metadata := temporal, cells := cells } :
                                FeatherV1.TimestampColumnObservation)) := by
                          simpa [FeatherV1.observeTimestampColumn, hcells, htype, hmd, htz, hcellsOk,
                            bind, Except.bind, Except.mapError, pure, Except.pure] using h
                        have hObs :
                            ({ name := column.name, metadata := temporal', cells := cells' } :
                              FeatherV1.TimestampColumnObservation) =
                            ({ name := name, metadata := temporal, cells := cells } :
                              FeatherV1.TimestampColumnObservation) := by
                          injection hEq
                        injection hObs with hname htemporal hEqCells
                        subst htemporal
                        have hmap' := (featherV1_observeTimestampCells_eq_ok_iff
                          (unit := metadata.unit) (start := 0) (rawCells := rawCells) (observed := cells')).mp
                          hcellsOk
                        cases hEqCells
                        refine ⟨metadata, tz, rawCells, rfl, htype, hname.symm, hmd, htz, ?_⟩
                        exact hmap'
          · have herr : FeatherV1.observeTimestampColumn policy column =
                .error (.notInt64Column column.type) := by
                simp [FeatherV1.observeTimestampColumn, hcells, htype]
            rw [herr] at h
            simp at h


theorem featherV1_observeTimestampColumn_complete {policy : TimezonePolicy}
    {name : String} {temporal : FeatherV1.Temporal}
    {rawCells : List (Option FeatherV1.Scalar)} {metadata : Arrow.Metadata} {tz : String}
    {cells : List (Option Instant)}
    (hmd : FeatherV1.toArrowMetadata temporal = .ok metadata)
    (htz : Arrow.checkInstantMetadata policy metadata = .ok tz)
    (hmap : rawCells.mapM (fun
      | none => some none
      | some (.int64 payload) =>
          some (some (Ticks.ofInt64 .utcInstant metadata.unit payload).denote)
      | some _ => none) = some cells) :
    FeatherV1.observeTimestampColumn policy ⟨name, .int64, .temporal temporal rawCells⟩ =
      .ok ⟨name, temporal, cells⟩ := by
  have hcellsOk := (featherV1_observeTimestampCells_eq_ok_iff
    (unit := metadata.unit) (start := 0) (rawCells := rawCells) (observed := cells)).mpr hmap
  simp [FeatherV1.observeTimestampColumn, hmd, htz, hcellsOk,
    bind, Except.bind, Except.mapError]
  rfl

theorem featherV1_observeTimestampColumn_notInt64 {policy : TimezonePolicy}
    {name : String} {type : Formats.Feather.V1.ValueType}
    {temporal : FeatherV1.Temporal} {rawCells : List (Option FeatherV1.Scalar)}
    (htype : type ≠ .int64) :
    FeatherV1.observeTimestampColumn policy ⟨name, type, .temporal temporal rawCells⟩ =
      .error (.notInt64Column type) := by
  simp [FeatherV1.observeTimestampColumn, htype]

theorem featherV1_observeTimestampColumn_policy_rejects {policy : TimezonePolicy}
    {name : String} {temporal : FeatherV1.Temporal}
    {rawCells : List (Option FeatherV1.Scalar)} {metadata : Arrow.Metadata} {err : DecodeError}
    (hmd : FeatherV1.toArrowMetadata temporal = .ok metadata)
    (hpolicy : Arrow.checkInstantMetadata policy metadata = .error err) :
    FeatherV1.observeTimestampColumn policy ⟨name, .int64, .temporal temporal rawCells⟩ =
      .error (.metadata err) := by
  simp [FeatherV1.observeTimestampColumn, hmd, hpolicy,
    bind, Except.bind, Except.mapError]

theorem featherV1_observeTimestampColumnAt_readFile_sound {input : KBytes}
    {framing : Formats.Feather.V1.LegacyFraming input} {policy : TimezonePolicy}
    {index : Nat} {observed : FeatherV1.TimestampColumnObservation} :
    (match Formats.Feather.V1.Physical.readFile framing with
    | .ok columns => FeatherV1.observeTimestampColumnAt policy index columns
    | .error _ => .error (.missingColumn index)) = .ok observed →
      ∃ table cells observation metadata tz rawCells,
        Formats.Feather.V1.Physical.Wire framing table cells observation ∧
        observation[index]? =
          some ⟨observed.name, .int64, .temporal observed.metadata rawCells⟩ ∧
        FeatherV1.toArrowMetadata observed.metadata = .ok metadata ∧
        Arrow.checkInstantMetadata policy metadata = .ok tz ∧
        rawCells.mapM (fun
          | none => some none
          | some (.int64 payload) =>
              some (some (Ticks.ofInt64 .utcInstant metadata.unit payload).denote)
          | some _ => none) = some observed.cells := by
  intro h
  cases hread : Formats.Feather.V1.Physical.readFile framing with
  | error err =>
      simp [hread] at h
  | ok observation =>
      rw [hread] at h
      rcases Formats.Feather.V1.Physical.readFile_sound hread with ⟨table, cells, wire⟩
      have hobs : FeatherV1.observeTimestampColumnAt policy index observation = .ok observed := by
        simpa using h
      unfold FeatherV1.observeTimestampColumnAt at hobs
      cases hcol : observation[index]? with
      | none =>
          simp [hcol] at hobs
      | some column =>
          rw [hcol] at hobs
          cases hcolres : FeatherV1.observeTimestampColumn policy column with
          | error err =>
              simp [Except.mapError, hcolres] at hobs
          | ok observed' =>
              have hobserved : observed' = observed := by
                simpa [Except.mapError, hcolres] using hobs
              subst observed'
              rcases featherV1_observeTimestampColumn_sound hcolres with
                ⟨metadata, tz, rawCells, hcells, htype, hname, hmd, htz, hmap⟩
              have hcolumn : column = ⟨observed.name, .int64, .temporal observed.metadata rawCells⟩ := by
                cases column
                simp at hcells htype hname ⊢
                subst hcells
                subst htype
                symm at hname
                subst hname
                simp
              refine ⟨table, cells, observation, metadata, tz, rawCells, wire, ?_, hmd, htz, hmap⟩
              simpa [hcolumn] using hcol


theorem featherV1_observeTimestampColumnAt_readFile_complete {input : KBytes}
    {framing : Formats.Feather.V1.LegacyFraming input} {policy : TimezonePolicy}
    {index : Nat} {observed : FeatherV1.TimestampColumnObservation}
    {table : Formats.Feather.V1.Table} {cells : List Formats.Feather.V1.Physical.Cells}
    {observation : List Formats.Feather.V1.Physical.PhysicalColumn}
    {metadata : Arrow.Metadata} {tz : String}
    {rawCells : List (Option FeatherV1.Scalar)}
    (wire : Formats.Feather.V1.Physical.Wire framing table cells observation)
    (hindex : observation[index]? =
      some ⟨observed.name, .int64, .temporal observed.metadata rawCells⟩)
    (hmd : FeatherV1.toArrowMetadata observed.metadata = .ok metadata)
    (htz : Arrow.checkInstantMetadata policy metadata = .ok tz)
    (hmap : rawCells.mapM (fun
      | none => some none
      | some (.int64 payload) =>
          some (some (Ticks.ofInt64 .utcInstant metadata.unit payload).denote)
      | some _ => none) = some observed.cells) :
    (match Formats.Feather.V1.Physical.readFile framing with
    | .ok columns => FeatherV1.observeTimestampColumnAt policy index columns
    | .error _ => .error (.missingColumn index)) = .ok observed := by
  have hcomplete := Formats.Feather.V1.Physical.readFile_complete wire
  have hcolumn : FeatherV1.observeTimestampColumn policy
      ⟨observed.name, .int64, .temporal observed.metadata rawCells⟩ = .ok observed :=
    featherV1_observeTimestampColumn_complete hmd htz hmap
  simp [hcomplete, FeatherV1.observeTimestampColumnAt, hindex, Except.mapError, hcolumn]

private theorem arrow_kind_eq_utcInstant_of_checkInstant {policy : TimezonePolicy}
    {metadata : Arrow.Metadata} {tz : String}
    (htz : Arrow.checkInstantMetadata policy metadata = .ok tz) :
    metadata.kind = .utcInstant := by
  apply (Silmaril.Formats.ColumnarTimestamp.Arrow.Metadata.kind_eq_utcInstant_iff metadata).2
  cases htime : metadata.timezone with
  | none =>
      have hnone : metadata.timezoneAnnotation = none := by
        simp [Silmaril.Formats.ColumnarTimestamp.Arrow.Metadata.timezoneAnnotation, htime]
      unfold Arrow.checkInstantMetadata at htz
      rw [hnone] at htz
      cases htz
  | some name =>
      by_cases hname : name = ""
      · subst name
        have hnone : metadata.timezoneAnnotation = none := by
          simp [Silmaril.Formats.ColumnarTimestamp.Arrow.Metadata.timezoneAnnotation, htime]
        unfold Arrow.checkInstantMetadata at htz
        rw [hnone] at htz
        cases htz
      · exact ⟨name, rfl, hname⟩

private theorem featherV1_present_instant_eq_arrow_slot {policy : TimezonePolicy}
    {binding : Formats.Arrow.TimestampBatch.Binding} {payload : Int64}
    {ticks : Formats.Arrow.TimestampBatch.Value binding} {tz : String}
    (htz : Arrow.checkInstantMetadata policy binding.metadata = .ok tz)
    (hdecode : binding.metadata.decode payload = ticks) :
    (Ticks.ofInt64 .utcInstant binding.metadata.unit payload).denote =
      (⟨ticks.denote.ticks⟩ : Instant) := by
  subst ticks
  have hkind : binding.metadata.kind = .utcInstant :=
    arrow_kind_eq_utcInstant_of_checkInstant htz
  apply congrArg Ticks.mk
  rw [Silmaril.Formats.ColumnarTimestamp.Arrow.Metadata.decode, hkind]
  simp [Ticks.denote]

private theorem featherV1_arrowSlots_mapM {policy : TimezonePolicy}
    {binding : Formats.Arrow.TimestampBatch.Binding}
    {rawCells : List (Option FeatherV1.Scalar)}
    {slots : Formats.Arrow.TimestampBatch.Column binding} {tz : String}
    (htz : Arrow.checkInstantMetadata policy binding.metadata = .ok tz)
    (hslots : List.Forall₂ (fun raw slot =>
      match raw, slot with
      | none, none => True
      | some (.int64 payload), some ticks => binding.metadata.decode payload = ticks
      | _, _ => False) rawCells slots) :
    rawCells.mapM (fun
      | none => some none
      | some (.int64 payload) =>
          some (some (Ticks.ofInt64 .utcInstant binding.metadata.unit payload).denote)
      | some _ => none) =
      some (slots.map (Option.map fun ticks => (⟨ticks.denote.ticks⟩ : Instant))) := by
  induction hslots with
  | nil => rfl
  | @cons raw slot raws slots hhead htail ih =>
      cases raw with
      | none =>
          cases slot with
          | none => simp [ih]
          | some ticks => simp at hhead
      | some scalar =>
          cases scalar with
          | int64 payload =>
              cases slot with
              | none => simp at hhead
              | some ticks =>
                  have hpresent :
                      (Ticks.ofInt64 .utcInstant binding.metadata.unit payload).denote =
                        (⟨ticks.denote.ticks⟩ : Instant) :=
                    featherV1_present_instant_eq_arrow_slot
                      (policy := policy) (binding := binding) htz hhead
                  simp [ih, hpresent]
          | int8 payload =>
              cases slot <;> simp at hhead
          | int16 payload =>
              cases slot <;> simp at hhead
          | int32 payload =>
              cases slot <;> simp at hhead
          | uint8 payload =>
              cases slot <;> simp at hhead
          | uint16 payload =>
              cases slot <;> simp at hhead
          | uint32 payload =>
              cases slot <;> simp at hhead
          | uint64 payload =>
              cases slot <;> simp at hhead
          | bool payload =>
              cases slot <;> simp at hhead
          | float32 payload =>
              cases slot <;> simp at hhead
          | float64 payload =>
              cases slot <;> simp at hhead

theorem featherV1_observeTimestampColumnAt_readFile_agrees_with_arrowSlots {input : KBytes}
    {framing : Formats.Feather.V1.LegacyFraming input} {policy : TimezonePolicy}
    {index : Nat} {table : Formats.Feather.V1.Table}
    {cells : List Formats.Feather.V1.Physical.Cells}
    {observation : List Formats.Feather.V1.Physical.PhysicalColumn}
    {name : String} {temporal : FeatherV1.Temporal}
    {rawCells : List (Option FeatherV1.Scalar)}
    {binding : Formats.Arrow.TimestampBatch.Binding}
    {slots : Formats.Arrow.TimestampBatch.Column binding}
    (wire : Formats.Feather.V1.Physical.Wire framing table cells observation)
    (hindex : observation[index]? = some ⟨name, .int64, .temporal temporal rawCells⟩)
    (hmd : FeatherV1.toArrowMetadata temporal = .ok binding.metadata)
    (hslots : List.Forall₂ (fun raw slot =>
      match raw, slot with
      | none, none => True
      | some (.int64 payload), some ticks => binding.metadata.decode payload = ticks
      | _, _ => False) rawCells slots) :
    match Arrow.checkInstantMetadata policy binding.metadata with
    | .ok _ =>
        (match Formats.Feather.V1.Physical.readFile framing with
        | .ok columns => FeatherV1.observeTimestampColumnAt policy index columns
        | .error _ => .error (.missingColumn index)) =
          .ok ⟨name, temporal, slots.map (Option.map fun ticks => (⟨ticks.denote.ticks⟩ : Instant))⟩
    | .error err =>
        (match Formats.Feather.V1.Physical.readFile framing with
        | .ok columns => FeatherV1.observeTimestampColumnAt policy index columns
        | .error _ => .error (.missingColumn index)) =
          .error (.column index (.metadata err)) := by
  cases htz : Arrow.checkInstantMetadata policy binding.metadata with
  | ok tz =>
      have hmap := featherV1_arrowSlots_mapM (policy := policy) (binding := binding) htz hslots
      let observed : FeatherV1.TimestampColumnObservation :=
        ⟨name, temporal, slots.map (Option.map fun ticks => (⟨ticks.denote.ticks⟩ : Instant))⟩
      have hmap' : rawCells.mapM (fun
          | none => some none
          | some (.int64 payload) =>
              some (some (Ticks.ofInt64 .utcInstant binding.metadata.unit payload).denote)
          | some _ => none) = some observed.cells := by
        simpa [observed] using hmap
      simpa [observed] using featherV1_observeTimestampColumnAt_readFile_complete
        (framing := framing) (policy := policy) (index := index)
        (observed := observed)
        (table := table) (cells := cells) (observation := observation)
        (metadata := binding.metadata) (tz := tz) (rawCells := rawCells)
        wire hindex hmd htz hmap'
  | error err =>
      have hcomplete := Formats.Feather.V1.Physical.readFile_complete wire
      have hcolumn :
          FeatherV1.observeTimestampColumn policy
            ⟨name, .int64, .temporal temporal rawCells⟩ = .error (.metadata err) :=
        featherV1_observeTimestampColumn_policy_rejects hmd htz
      simp [hcomplete, FeatherV1.observeTimestampColumnAt, hindex, Except.mapError, hcolumn]

private theorem featherV1_arrowEntries_agree_with_slots
    {binding : Formats.Arrow.TimestampBatch.Binding} {validity : KBytes}
    {rawCells : List (Option FeatherV1.Scalar)}
    {entries : List (Formats.Arrow.TimestampBatch.Value binding × Nat)}
    {slots : Formats.Arrow.TimestampBatch.Column binding}
    (hraw : List.Forall₂ (fun raw entry =>
      match raw with
      | none => Formats.Arrow.Body.validAt validity entry.2 = some false
      | some (.int64 payload) =>
          Formats.Arrow.Body.validAt validity entry.2 = some true ∧
            binding.metadata.decode payload = entry.1
      | some _ => False) rawCells entries)
    (hplaced : List.Forall₂ (Formats.Arrow.TimestampBatch.SlotWire validity) entries slots) :
    List.Forall₂ (fun raw slot =>
      match raw, slot with
      | none, none => True
      | some (.int64 payload), some ticks => binding.metadata.decode payload = ticks
      | _, _ => False) rawCells slots := by
  induction hraw generalizing slots with
  | nil =>
      cases hplaced
      exact .nil
  | @cons raw entry raws entries hhead htail ih =>
      cases hplaced with
      | @cons entry' slot entries' slots' hslot hplaced' =>
          constructor
          · cases raw with
            | none =>
                rcases hslot with ⟨valid, hvalid, hvalue⟩
                have : valid = false := by
                  have hsome : some valid = some false := by simpa [hvalid] using hhead.symm
                  injection hsome
                subst valid
                have hslotnone : slot = none := by simpa using hvalue
                simp [hslotnone]
            | some scalar =>
                cases scalar with
                | int64 payload =>
                    rcases hslot with ⟨valid, hvalid, hvalue⟩
                    have hbit : Formats.Arrow.Body.validAt validity entry.2 = some true := hhead.1
                    have : valid = true := by
                      have hsome : some valid = some true := by simpa [hvalid] using hbit.symm
                      injection hsome
                    subst valid
                    have hslotsome : slot = some entry.1 := by simpa using hvalue
                    simpa [hslotsome] using hhead.2
                | int8 payload => cases hhead
                | int16 payload => cases hhead
                | int32 payload => cases hhead
                | uint8 payload => cases hhead
                | uint16 payload => cases hhead
                | uint32 payload => cases hhead
                | uint64 payload => cases hhead
                | bool payload => cases hhead
                | float32 payload => cases hhead
                | float64 payload => cases hhead
          · exact ih hplaced'

theorem featherV1_observeTimestampColumnAt_readFile_agrees_with_arrowReadBatch {input : KBytes}
    {framing : Formats.Feather.V1.LegacyFraming input} {policy : TimezonePolicy}
    {index : Nat} {table : Formats.Feather.V1.Table}
    {cells : List Formats.Feather.V1.Physical.Cells}
    {observation : List Formats.Feather.V1.Physical.PhysicalColumn}
    {limits : Formats.Arrow.Limits}
    {schemaMetadata recordMetadata body : KBytes}
    {arrowObservation : Formats.Arrow.TimestampBatch.Observation}
    {temporal : FeatherV1.Temporal}
    {rawCells : List (Option FeatherV1.Scalar)}
    (wire : Formats.Feather.V1.Physical.Wire framing table cells observation)
    (hread : Formats.Arrow.TimestampBatch.readBatch limits schemaMetadata recordMetadata body =
      .ok arrowObservation)
    (hindex : observation[index]? =
      some ⟨arrowObservation.binding.name, .int64, .temporal temporal rawCells⟩)
    (hmd : FeatherV1.toArrowMetadata temporal = .ok arrowObservation.binding.metadata)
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
        | .ok columns => FeatherV1.observeTimestampColumnAt policy index columns
        | .error _ => .error (.missingColumn index)) =
          .ok ⟨arrowObservation.binding.name, temporal,
            arrowObservation.slots.map (Option.map fun ticks => (⟨ticks.denote.ticks⟩ : Instant))⟩
    | .error err =>
        (match Formats.Feather.V1.Physical.readFile framing with
        | .ok columns => FeatherV1.observeTimestampColumnAt policy index columns
        | .error _ => .error (.missingColumn index)) =
          .error (.column index (.metadata err)) := by
  obtain ⟨_, _, _, _, message, view, ticks,
      _, _, hmessage, hview, hticks, hplaced, _, _⟩ :=
    Formats.Arrow.TimestampBatch.readBatch_sound hread
  have hslots := featherV1_arrowEntries_agree_with_slots
    (binding := arrowObservation.binding) (validity := view.validity)
    (rawCells := rawCells) (entries := ticks.zipIdx) (slots := arrowObservation.slots)
    (hraw hmessage hview hticks) hplaced
  exact
    featherV1_observeTimestampColumnAt_readFile_agrees_with_arrowSlots
      (framing := framing) (policy := policy) (index := index)
      (table := table) (cells := cells) (observation := observation)
      (name := arrowObservation.binding.name) (temporal := temporal) (rawCells := rawCells)
      (binding := arrowObservation.binding) (slots := arrowObservation.slots)
      wire hindex hmd hslots

theorem featherV1_observeTimestampColumnAt_readFile_agrees_with_arrowEmit {input : KBytes}
    {framing : Formats.Feather.V1.LegacyFraming input} {policy : TimezonePolicy}
    {index : Nat} {table : Formats.Feather.V1.Table}
    {cells : List Formats.Feather.V1.Physical.Cells}
    {observation : List Formats.Feather.V1.Physical.PhysicalColumn}
    {limits : Formats.Arrow.ObservationLimits}
    {binding : Formats.Arrow.TimestampBatch.Binding}
    {slots : Formats.Arrow.TimestampBatch.Column binding}
    {arrowWire : KBytes}
    {temporal : FeatherV1.Temporal}
    {rawCells : List (Option FeatherV1.Scalar)}
    (wire : Formats.Feather.V1.Physical.Wire framing table cells observation)
    (hemit : Formats.Arrow.TimestampStream.Writer.emit limits binding [slots] = .ok arrowWire)
    (hindex : observation[index]? =
      some ⟨binding.name, .int64, .temporal temporal rawCells⟩)
    (hmd : FeatherV1.toArrowMetadata temporal = .ok binding.metadata)
    (hslots : List.Forall₂ (fun raw slot =>
      match raw, slot with
      | none, none => True
      | some (.int64 payload), some ticks => binding.metadata.decode payload = ticks
      | _, _ => False) rawCells slots) :
    Formats.Arrow.TimestampStream.read limits.ipc arrowWire = .ok ⟨binding, [slots]⟩ ∧
      match Arrow.checkInstantMetadata policy binding.metadata with
      | .ok _ =>
          (match Formats.Feather.V1.Physical.readFile framing with
          | .ok columns => FeatherV1.observeTimestampColumnAt policy index columns
          | .error _ => .error (.missingColumn index)) =
            .ok ⟨binding.name, temporal,
              slots.map (Option.map fun ticks => (⟨ticks.denote.ticks⟩ : Instant))⟩
      | .error err =>
          (match Formats.Feather.V1.Physical.readFile framing with
          | .ok columns => FeatherV1.observeTimestampColumnAt policy index columns
          | .error _ => .error (.missingColumn index)) =
            .error (.column index (.metadata err)) := by
  refine ⟨?_, ?_⟩
  · exact Formats.Arrow.TimestampStream.Writer.emit_roundtrip hemit
  · exact
      featherV1_observeTimestampColumnAt_readFile_agrees_with_arrowSlots
        (framing := framing) (policy := policy) (index := index)
        (table := table) (cells := cells) (observation := observation)
        (name := binding.name) (temporal := temporal) (rawCells := rawCells)
        (binding := binding) (slots := slots)
        wire hindex hmd hslots

private theorem arrow_encoded_slot_eq_instant {policy : TimezonePolicy}
    {metadata : Arrow.Metadata} {instant : Instant} {payload : Int64} {tz : String}
    (htz : Arrow.checkInstantMetadata policy metadata = .ok tz)
    (henc : Arrow.encodeInt64 policy metadata instant = .ok payload) :
    (⟨(metadata.decode payload).denote.ticks⟩ : Instant) = instant := by
  have hcell : Arrow.encodeCell policy metadata instant = .ok (some payload) := by
    simp [Arrow.encodeCell, henc, Except.map]
  have hdec := arrow_decodeCell_encodeCell hcell
  unfold Arrow.decodeCell at hdec
  simp [htz, Bind.bind, Except.bind] at hdec
  exact hdec

private theorem featherV1_toArrowSlots_sound {policy : TimezonePolicy}
    {binding : Formats.Arrow.TimestampBatch.Binding} {tz : String}
    {start : Nat} {cells : List (Option Instant)}
    {slots : Formats.Arrow.TimestampBatch.Column binding}
    (htz : Arrow.checkInstantMetadata policy binding.metadata = .ok tz)
    (hslots : FeatherV1.toArrowSlots policy binding start cells = .ok slots) :
    cells = slots.map (Option.map fun ticks => (⟨ticks.denote.ticks⟩ : Instant)) := by
  induction cells generalizing start slots with
  | nil =>
      simp [FeatherV1.toArrowSlots] at hslots
      subst hslots
      rfl
  | cons cell rest ih =>
      cases cell with
      | none =>
          cases htail : FeatherV1.toArrowSlots policy binding (start + 1) rest with
          | error err =>
              simp [FeatherV1.toArrowSlots, htail] at hslots
          | ok tail =>
              simp [FeatherV1.toArrowSlots, htail] at hslots
              cases hslots
              simpa using ih (start := start + 1) (slots := tail) htail
      | some instant =>
          cases henc : Arrow.encodeInt64 policy binding.metadata instant with
          | error err =>
              simp [FeatherV1.toArrowSlots, henc, Except.mapError] at hslots
              cases hslots
          | ok payload =>
              cases htail : FeatherV1.toArrowSlots policy binding (start + 1) rest with
              | error err =>
                  simp [FeatherV1.toArrowSlots, henc, htail, Except.mapError] at hslots
                  cases hslots
              | ok tail =>
                  simp [FeatherV1.toArrowSlots, henc, htail] at hslots
                  cases hslots
                  have hhead : (⟨(binding.metadata.decode payload).denote.ticks⟩ : Instant) = instant :=
                    arrow_encoded_slot_eq_instant htz henc
                  simp [hhead]
                  simpa using ih (start := start + 1) (slots := tail) htail

theorem featherV1_toArrowObservation_sound {policy : TimezonePolicy}
    {observed : FeatherV1.TimestampColumnObservation}
    {arrowObservation : Formats.Arrow.TimestampBatch.Observation}
    (h : FeatherV1.toArrowObservation policy observed = .ok arrowObservation) :
    ∃ tz,
      arrowObservation.binding.name = observed.name ∧
      arrowObservation.binding.nullable = true ∧
      FeatherV1.toArrowMetadata observed.metadata = .ok arrowObservation.binding.metadata ∧
      Arrow.checkInstantMetadata policy arrowObservation.binding.metadata = .ok tz ∧
      observed.cells = arrowObservation.slots.map
        (Option.map fun ticks => (⟨ticks.denote.ticks⟩ : Instant)) := by
  cases hmdEnc : FeatherV1.toEncodeArrowMetadata observed.metadata with
  | error err =>
      have hobs : FeatherV1.toArrowObservation policy observed =
          Except.error (FeatherV1.ArrowObservationError.metadata err) := by
        unfold FeatherV1.toArrowObservation
        rw [hmdEnc]
        rfl
      rw [hobs] at h
      cases h
  | ok metadata =>
      let binding : Formats.Arrow.TimestampBatch.Binding := ⟨observed.name, true, metadata⟩
      cases hcheckEnc : Arrow.checkEncodeMetadata policy metadata with
      | error err =>
          have hobs : FeatherV1.toArrowObservation policy observed =
              Except.error (FeatherV1.ArrowObservationError.metadata err) := by
            have hmd : Except.mapError FeatherV1.ArrowObservationError.metadata
                (FeatherV1.toEncodeArrowMetadata observed.metadata) = Except.ok metadata := by
              exact congrArg (Except.mapError FeatherV1.ArrowObservationError.metadata) hmdEnc
            have hcheck : Except.mapError FeatherV1.ArrowObservationError.metadata
                (Arrow.checkEncodeMetadata policy metadata) =
                Except.error (FeatherV1.ArrowObservationError.metadata err) := by
              exact congrArg (Except.mapError FeatherV1.ArrowObservationError.metadata) hcheckEnc
            unfold FeatherV1.toArrowObservation
            rw [hmd]
            change
              (do
                let _ ← Except.mapError FeatherV1.ArrowObservationError.metadata
                  (Arrow.checkEncodeMetadata policy metadata)
                Formats.Arrow.TimestampBatch.Observation.mk
                    { name := observed.name, nullable := true, metadata := metadata } <$>
                  FeatherV1.toArrowSlots policy
                    { name := observed.name, nullable := true, metadata := metadata } 0
                    observed.cells) =
                Except.error (FeatherV1.ArrowObservationError.metadata err)
            rw [hcheck]
            rfl
          rw [hobs] at h
          cases h
      | ok tz =>
          cases hslots : FeatherV1.toArrowSlots policy binding 0 observed.cells with
          | error err =>
              have hslots' : FeatherV1.toArrowSlots policy
                  { name := observed.name, nullable := true, metadata := metadata } 0
                  observed.cells = Except.error err := by
                simpa [binding] using hslots
              have hobs : FeatherV1.toArrowObservation policy observed = Except.error err := by
                have hmd : Except.mapError FeatherV1.ArrowObservationError.metadata
                    (FeatherV1.toEncodeArrowMetadata observed.metadata) = Except.ok metadata := by
                  exact congrArg (Except.mapError FeatherV1.ArrowObservationError.metadata) hmdEnc
                have hcheck : Except.mapError FeatherV1.ArrowObservationError.metadata
                    (Arrow.checkEncodeMetadata policy metadata) = Except.ok tz := by
                  exact congrArg (Except.mapError FeatherV1.ArrowObservationError.metadata) hcheckEnc
                unfold FeatherV1.toArrowObservation
                rw [hmd]
                change
                  (do
                    let _ ← Except.mapError FeatherV1.ArrowObservationError.metadata
                      (Arrow.checkEncodeMetadata policy metadata)
                    Formats.Arrow.TimestampBatch.Observation.mk
                        { name := observed.name, nullable := true, metadata := metadata } <$>
                      FeatherV1.toArrowSlots policy
                        { name := observed.name, nullable := true, metadata := metadata } 0
                        observed.cells) =
                    Except.error err
                rw [hcheck, hslots']
                rfl
              rw [hobs] at h
              cases h
          | ok slots =>
              have hslots' : FeatherV1.toArrowSlots policy
                  { name := observed.name, nullable := true, metadata := metadata } 0
                  observed.cells = Except.ok slots := by
                simpa [binding] using hslots
              have hobs : FeatherV1.toArrowObservation policy observed =
                  Except.ok (⟨binding, slots⟩ : Formats.Arrow.TimestampBatch.Observation) := by
                have hmd : Except.mapError FeatherV1.ArrowObservationError.metadata
                    (FeatherV1.toEncodeArrowMetadata observed.metadata) = Except.ok metadata := by
                  exact congrArg (Except.mapError FeatherV1.ArrowObservationError.metadata) hmdEnc
                have hcheck : Except.mapError FeatherV1.ArrowObservationError.metadata
                    (Arrow.checkEncodeMetadata policy metadata) = Except.ok tz := by
                  exact congrArg (Except.mapError FeatherV1.ArrowObservationError.metadata) hcheckEnc
                unfold FeatherV1.toArrowObservation
                rw [hmd]
                change
                  (do
                    let _ ← Except.mapError FeatherV1.ArrowObservationError.metadata
                      (Arrow.checkEncodeMetadata policy metadata)
                    Formats.Arrow.TimestampBatch.Observation.mk
                        { name := observed.name, nullable := true, metadata := metadata } <$>
                      FeatherV1.toArrowSlots policy
                        { name := observed.name, nullable := true, metadata := metadata } 0
                        observed.cells) =
                    Except.ok (⟨binding, slots⟩ : Formats.Arrow.TimestampBatch.Observation)
                rw [hcheck, hslots']
                rfl
              rw [hobs] at h
              injection h with harrow
              cases harrow
              have hmd : FeatherV1.toArrowMetadata observed.metadata = .ok metadata :=
                (featherV1_toArrow_iff_toEncode observed.metadata metadata).mpr hmdEnc
              have htz : Arrow.checkInstantMetadata policy metadata = .ok tz :=
                (arrow_checkInstant_iff_checkEncode policy metadata tz).mpr hcheckEnc
              refine ⟨tz, rfl, rfl, hmd, htz, ?_⟩
              exact featherV1_toArrowSlots_sound (binding := binding) htz hslots

theorem featherV1_observeTimestampColumnAtToArrowObservation_observe_error
    {policy : TimezonePolicy} {index : Nat}
    {columns : List Formats.Feather.V1.Physical.PhysicalColumn}
    {err : FeatherV1.TableTimestampColumnError}
    (h : FeatherV1.observeTimestampColumnAt policy index columns = .error err) :
    FeatherV1.observeTimestampColumnAtToArrowObservation policy index columns =
      .error (.observe err) := by
  unfold FeatherV1.observeTimestampColumnAtToArrowObservation
  rw [h]
  rfl

theorem featherV1_observeTimestampColumnAtToArrowEmit {input : KBytes}
    {framing : Formats.Feather.V1.LegacyFraming input} {policy : TimezonePolicy}
    {index : Nat} {table : Formats.Feather.V1.Table}
    {cells : List Formats.Feather.V1.Physical.Cells}
    {observation : List Formats.Feather.V1.Physical.PhysicalColumn}
    {limits : Formats.Arrow.ObservationLimits}
    {arrowObservation : Formats.Arrow.TimestampBatch.Observation}
    {arrowWire : KBytes}
    (wire : Formats.Feather.V1.Physical.Wire framing table cells observation)
    (hadapt : FeatherV1.observeTimestampColumnAtToArrowObservation policy index observation =
      .ok arrowObservation)
    (hemit : Formats.Arrow.TimestampStream.Writer.emit limits
      arrowObservation.binding [arrowObservation.slots] = .ok arrowWire) :
    Formats.Arrow.TimestampStream.read limits.ipc arrowWire =
        .ok ⟨arrowObservation.binding, [arrowObservation.slots]⟩ ∧
      ∃ observed : FeatherV1.TimestampColumnObservation,
        (match Formats.Feather.V1.Physical.readFile framing with
        | .ok columns => FeatherV1.observeTimestampColumnAt policy index columns
        | .error _ => .error (.missingColumn index)) = .ok observed ∧
        observed.name = arrowObservation.binding.name ∧
        arrowObservation.binding.nullable = true ∧
        FeatherV1.toArrowMetadata observed.metadata = .ok arrowObservation.binding.metadata ∧
        observed.cells = arrowObservation.slots.map
          (Option.map fun ticks => (⟨ticks.denote.ticks⟩ : Instant)) := by
  have hcomplete := Formats.Feather.V1.Physical.readFile_complete wire
  unfold FeatherV1.observeTimestampColumnAtToArrowObservation at hadapt
  cases hobs : FeatherV1.observeTimestampColumnAt policy index observation with
  | error err =>
      simp [hobs, Except.mapError] at hadapt
      cases hadapt
  | ok observed =>
      rw [hobs] at hadapt
      obtain ⟨tz, hname, hnullable, hmd, _, hcells⟩ :=
        featherV1_toArrowObservation_sound hadapt
      refine ⟨Formats.Arrow.TimestampStream.Writer.emit_roundtrip hemit, ?_⟩
      refine ⟨observed, ?_, hname.symm, hnullable, hmd, hcells⟩
      simp [hcomplete, hobs]

theorem featherV1_emitTimestampColumnAtToArrowIpc_readback {input : KBytes}
    {framing : Formats.Feather.V1.LegacyFraming input} {policy : TimezonePolicy}
    {index : Nat} {table : Formats.Feather.V1.Table}
    {cells : List Formats.Feather.V1.Physical.Cells}
    {observation : List Formats.Feather.V1.Physical.PhysicalColumn}
    {limits : Formats.Arrow.ObservationLimits}
    {arrowWire : KBytes}
    (wire : Formats.Feather.V1.Physical.Wire framing table cells observation)
    (h : FeatherV1.emitTimestampColumnAtToArrowIpc limits policy index framing = .ok arrowWire) :
    ∃ arrowObservation : Formats.Arrow.TimestampBatch.Observation,
      ∃ tz,
        Formats.Arrow.TimestampStream.read limits.ipc arrowWire =
            .ok ⟨arrowObservation.binding, [arrowObservation.slots]⟩ ∧
          FeatherV1.observeTimestampColumnAtToArrowObservation policy index observation =
            .ok arrowObservation ∧
          ∃ observed : FeatherV1.TimestampColumnObservation,
            (match Formats.Feather.V1.Physical.readFile framing with
            | .ok columns => FeatherV1.observeTimestampColumnAt policy index columns
            | .error _ => .error (.missingColumn index)) = .ok observed ∧
            observed.name = arrowObservation.binding.name ∧
            arrowObservation.binding.nullable = true ∧
            FeatherV1.toArrowMetadata observed.metadata = .ok arrowObservation.binding.metadata ∧
            Arrow.checkInstantMetadata policy arrowObservation.binding.metadata = .ok tz ∧
            observed.cells = arrowObservation.slots.map
              (Option.map fun ticks => (⟨ticks.denote.ticks⟩ : Instant)) := by
  have hcomplete := Formats.Feather.V1.Physical.readFile_complete wire
  have h' :
      (do
        let columns ← Except.ok observation
        let arrowObservation ←
          Except.mapError FeatherV1.ArrowIpcError.ofObservation
            (FeatherV1.observeTimestampColumnAtToArrowObservation policy index columns)
        Except.mapError FeatherV1.ArrowIpcError.writer
          (Formats.Arrow.TimestampStream.Writer.emit limits arrowObservation.binding
            [arrowObservation.slots])) = Except.ok arrowWire := by
    simpa [FeatherV1.emitTimestampColumnAtToArrowIpc, hcomplete, Except.mapError] using h
  cases hadapt : FeatherV1.observeTimestampColumnAtToArrowObservation policy index observation with
  | error err =>
      change (do
          let arrowObservation ←
            Except.mapError FeatherV1.ArrowIpcError.ofObservation
              (FeatherV1.observeTimestampColumnAtToArrowObservation policy index observation)
          Except.mapError FeatherV1.ArrowIpcError.writer
            (Formats.Arrow.TimestampStream.Writer.emit limits arrowObservation.binding
              [arrowObservation.slots])) = Except.ok arrowWire at h'
      rw [hadapt] at h'
      change Except.error (FeatherV1.ArrowIpcError.ofObservation err) = Except.ok arrowWire at h'
      cases h'
  | ok arrowObservation =>
      change (do
          let arrowObservation ←
            Except.mapError FeatherV1.ArrowIpcError.ofObservation
              (FeatherV1.observeTimestampColumnAtToArrowObservation policy index observation)
          Except.mapError FeatherV1.ArrowIpcError.writer
            (Formats.Arrow.TimestampStream.Writer.emit limits arrowObservation.binding
              [arrowObservation.slots])) = Except.ok arrowWire at h'
      rw [hadapt] at h'
      change Except.mapError FeatherV1.ArrowIpcError.writer
          (Formats.Arrow.TimestampStream.Writer.emit limits arrowObservation.binding
            [arrowObservation.slots]) = Except.ok arrowWire at h'
      cases hemit : Formats.Arrow.TimestampStream.Writer.emit limits
          arrowObservation.binding [arrowObservation.slots] with
      | error err =>
          rw [hemit] at h'
          change Except.error (FeatherV1.ArrowIpcError.writer err) = Except.ok arrowWire at h'
          cases h'
      | ok emitted =>
          rw [hemit] at h'
          change Except.ok emitted = Except.ok arrowWire at h'
          cases h'
          obtain ⟨hreadback, observed, hobs, hname, hnullable, hmd, hcells⟩ :=
            featherV1_observeTimestampColumnAtToArrowEmit
              (framing := framing) (policy := policy) (index := index)
              (table := table) (cells := cells) (observation := observation)
              (limits := limits) (arrowObservation := arrowObservation) (arrowWire := arrowWire)
              wire hadapt hemit
          have hobserve : FeatherV1.observeTimestampColumnAt policy index observation = .ok observed := by
            simpa [hcomplete] using hobs
          have hadaptObserved := hadapt
          unfold FeatherV1.observeTimestampColumnAtToArrowObservation at hadaptObserved
          rw [hobserve] at hadaptObserved
          obtain ⟨tz, _, _, _, htz, _⟩ := featherV1_toArrowObservation_sound hadaptObserved
          exact ⟨arrowObservation, tz, hreadback, rfl,
            observed, hobs, hname, hnullable, hmd, htz, hcells⟩

/-! ## SQLite laws -/

theorem sqlite_decodeCell_unixSeconds_eq_ok_iff {cell : SqlValue} {instant : Instant} :
    Sqlite.decodeCell .unixSecondsInt64 cell = .ok instant ↔
      ∃ payload : Int64, cell = .integer payload ∧
        (Ticks.ofInt64 .utcInstant .second payload).denote = instant := by
  cases cell with
  | null => simp [Sqlite.decodeCell]
  | integer payload => simp [Sqlite.decodeCell]
  | real _ => simp [Sqlite.decodeCell]
  | text _ => simp [Sqlite.decodeCell]
  | blob _ => simp [Sqlite.decodeCell]

theorem sqlite_decodeCell_unixSeconds_encodeCell {instant : Instant} {cell : SqlValue}
    (h : Sqlite.encodeCell .unixSecondsInt64 instant = .ok cell) :
    Sqlite.decodeCell .unixSecondsInt64 cell = .ok instant := by
  unfold Sqlite.encodeCell at h
  cases ht : instant.toInt64 .second with
  | error e => simp [ht, Except.map, Except.mapError] at h
  | ok payload =>
    simp only [ht, Except.map, Except.mapError, Except.ok.injEq] at h
    subst h
    have hden := Ticks.toInt64_eq_ok_iff.mp ht
    rw [instant_denote] at hden
    exact sqlite_decodeCell_unixSeconds_eq_ok_iff.mpr ⟨payload, rfl, hden.symm⟩

theorem sqlite_encodeCell_unixSeconds_decodeCell {cell : SqlValue} {instant : Instant}
    (h : Sqlite.decodeCell .unixSecondsInt64 cell = .ok instant) :
    Sqlite.encodeCell .unixSecondsInt64 instant = .ok cell := by
  obtain ⟨payload, rfl, hden⟩ := sqlite_decodeCell_unixSeconds_eq_ok_iff.mp h
  have ht : instant.toInt64 .second = .ok payload := by
    apply Ticks.toInt64_eq_ok_iff.mpr
    rw [instant_denote]
    exact hden.symm
  simp [Sqlite.encodeCell, ht, Except.map, Except.mapError]

theorem sqlite_encodeCell_unixSeconds_succeeds_iff (instant : Instant) :
    (∃ cell, Sqlite.encodeCell .unixSecondsInt64 instant = .ok cell) ↔
      instant.ticks % 1000000000 = 0 ∧
        Int64.minValue.toInt ≤ instant.ticks / 1000000000 ∧
        instant.ticks / 1000000000 ≤ Int64.maxValue.toInt := by
  constructor
  · rintro ⟨cell, hcell⟩
    have hdec := sqlite_decodeCell_unixSeconds_encodeCell hcell
    obtain ⟨payload, _, hden⟩ := sqlite_decodeCell_unixSeconds_eq_ok_iff.mp hdec
    have ht : instant.ticks = payload.toInt * 1000000000 := by
      simpa [Ticks.denote, Ticks.ofInt64, TickUnit.nanosecondsPerTick] using
        (congrArg Ticks.ticks hden).symm
    have hmod : instant.ticks % 1000000000 = 0 := by
      rw [ht]; exact Int.mul_emod_left _ _
    have hdiv : instant.ticks / 1000000000 = payload.toInt := by
      rw [ht]; exact Int.mul_ediv_cancel _ (by decide)
    rw [hdiv]
    exact ⟨hmod, Int64.le_toInt payload, Int64.toInt_le payload⟩
  · rintro ⟨hmod, hlo, hhi⟩
    let payload : Int64 := Int64.ofIntLE (instant.ticks / 1000000000) hlo hhi
    have hto : payload.toInt = instant.ticks / 1000000000 := Int64.toInt_ofIntLE
    have hden : (Ticks.ofInt64 .utcInstant .second payload).denote = instant := by
      cases instant with
      | mk ticks =>
        apply congrArg Ticks.mk
        change payload.toInt * 1000000000 = ticks
        rw [hto, Int.mul_comm]
        have := Int.mul_ediv_add_emod ticks 1000000000
        rw [hmod, Int.add_zero] at this
        exact this
    have ht : instant.toInt64 .second = .ok payload := by
      apply Ticks.toInt64_eq_ok_iff.mpr
      rw [instant_denote]
      exact hden.symm
    exact ⟨.integer payload, by simp [Sqlite.encodeCell, ht, Except.map, Except.mapError]⟩

private theorem fromUTF8?_toUTF8 (s : String) : String.fromUTF8? s.toUTF8 = some s := by
  simp [String.fromUTF8?, String.fromUTF8, s.isValidUTF8]

theorem sqlite_decodeCell_iso8601_utf8 (unit : TickUnit) (s : String) :
    Sqlite.decodeCell (.iso8601Utf8Text unit) (.text (Text.utf8 s)) =
      match Silmaril.Formats.ISO8601.parse s with
      | .error err => .error (.sqliteIso8601 err)
      | .ok dt => .ok dt.utcTicks := by
  unfold Sqlite.decodeCell Text.utf8
  dsimp only
  rw [ite_eq_right (by decide : ¬ (SQLite.Relational.TextEncoding.utf8 ≠ .utf8)), fromUTF8?_toUTF8]
  rfl

theorem sqlite_decodeCell_iso8601_encodeCell {unit : TickUnit} {instant : Instant}
    {cell : SqlValue} (h : Sqlite.encodeCell (.iso8601Utf8Text unit) instant = .ok cell) :
    Sqlite.decodeCell (.iso8601Utf8Text unit) cell = .ok instant := by
  unfold Sqlite.encodeCell at h
  cases hr : instant.rescale unit with
  | none => simp [hr] at h
  | some ticks =>
    simp only [hr] at h
    cases hf : Silmaril.Formats.ISO8601.UTCText.format ticks with
    | error e =>
      cases e
      simp [hf] at h
    | ok text =>
      simp only [hf, Except.ok.injEq] at h
      subst h
      obtain ⟨parsed, hparse, _, hrescale⟩ := Silmaril.Formats.ISO8601.UTCText.parse_format hf
      have hden1 : instant.denote = ticks.denote := Ticks.rescale_eq_some_iff.mp hr
      have hden2 : parsed.utcTicks.denote = ticks.denote := Ticks.rescale_eq_some_iff.mp hrescale
      have heq : parsed.utcTicks = instant := by
        have := hden2.trans hden1.symm
        rw [instant_denote, instant_denote] at this
        exact this
      unfold Sqlite.decodeCell Text.utf8
      dsimp only
      rw [ite_eq_right (by decide : ¬ (SQLite.Relational.TextEncoding.utf8 ≠ .utf8)), fromUTF8?_toUTF8]
      dsimp only
      rw [hparse]
      exact congrArg Except.ok heq

theorem sqlite_encodeCell_iso8601_nanos_succeeds_iff (instant : Instant) :
    (∃ cell, Sqlite.encodeCell (.iso8601Utf8Text .nanosecond) instant = .ok cell) ↔
      let year := (CivilTime.ofTicks instant).date.year
      0 ≤ year ∧ year < 10000 := by
  have hres : instant.rescale .nanosecond = some instant := by
    apply Ticks.rescale_eq_some_iff.mpr
    rfl
  dsimp only [Sqlite.encodeCell]
  rw [hres]
  cases hf : Silmaril.Formats.ISO8601.UTCText.format instant with
  | ok text =>
    simp only [hf, Except.ok.injEq, exists_eq', true_iff]
    by_contra hnot
    have hout : (CivilTime.ofTicks instant).date.year < 0 ∨
        10000 ≤ (CivilTime.ofTicks instant).date.year := by omega
    have herr := (Silmaril.Formats.ISO8601.UTCText.format_eq_error_iff instant
      (CivilTime.ofTicks instant).date.year).mpr ⟨rfl, hout⟩
    rw [hf] at herr
    cases herr
  | error e =>
    cases e with
    | yearOutOfRange year =>
      simp only [hf, reduceCtorEq, exists_false, false_iff]
      obtain ⟨rfl, hout⟩ :=
        (Silmaril.Formats.ISO8601.UTCText.format_eq_error_iff instant year).mp hf
      omega

theorem sqlite_decodeOrderedColumn_length {Row : Type*} {profile : Sqlite.Profile}
    {extract : Row → SqlValue} {rows : List Row} {instants : List Instant}
    (h : Sqlite.decodeOrderedColumn profile extract (.ordered rows) = .ok instants) :
    instants.length = rows.length := by
  unfold Sqlite.decodeOrderedColumn Sqlite.requireOrdered at h
  cases hd : decodeColumn (fun r => Sqlite.decodeCell profile (extract r)) rows with
  | error e => simp [hd, Except.mapError] at h
  | ok res =>
    simp only [hd, Except.mapError, Except.ok.injEq] at h
    subst h
    exact decodeColumnAux_length hd

theorem sqlite_decodeOrderedColumn_getElem {Row : Type*} {profile : Sqlite.Profile}
    {extract : Row → SqlValue} {rows : List Row} {instants : List Instant}
    (h : Sqlite.decodeOrderedColumn profile extract (.ordered rows) = .ok instants) :
    ∀ (i : Nat) (hi : i < rows.length),
      Sqlite.decodeCell profile (extract rows[i]) =
        .ok (instants[i]'(by rw [sqlite_decodeOrderedColumn_length h]; exact hi)) := by
  unfold Sqlite.decodeOrderedColumn Sqlite.requireOrdered at h
  cases hd : decodeColumn (fun r => Sqlite.decodeCell profile (extract r)) rows with
  | error e => simp [hd, Except.mapError] at h
  | ok res =>
    simp only [hd, Except.mapError, Except.ok.injEq] at h
    subst h
    exact decodeColumnAux_getElem hd

/-! ## Unified FormatProfile round-trip -/

theorem formatProfile_decodeCell_encodeCell {profile : FormatProfile}
    {instant : Instant} {cell : profile.Cell}
    (h : profile.encodeCell instant = .ok cell) :
    profile.decodeCell cell = .ok instant := by
  cases profile with
  | parquet descriptor => exact parquet_decodeCell_encodeCell h
  | arrow policy metadata => exact arrow_decodeCell_encodeCell h
  | featherV1 policy temporal => exact featherV1_decodeCell_encodeCell h
  | sqlite p =>
    cases p with
    | unixSecondsInt64 => exact sqlite_decodeCell_unixSeconds_encodeCell h
    | iso8601Utf8Text unit => exact sqlite_decodeCell_iso8601_encodeCell h

end Silmaril.Proofs.Formats.TimeSeriesTimestamp
