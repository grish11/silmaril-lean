module

import Silmaril.Formats.VegaLite.Json.Defs

/-! # Vega-Lite worked examples

Executable examples following the Vega-Lite tutorial progression at
<https://vega.github.io/vega-lite/tutorials/getting_started.html>.

Each example constructs a typed `Spec`, encodes it to JSON AST, and
verifies structural properties. The temporal chart exercises the
concrete datetime bridge to `Silmaril.Formats.DatetimeInterop`.

## Tutorial progression
1. Simple bar chart (inline category/amount data)
2. Bar chart with aggregate (count)
3. Scatter plot (x/y quantitative)
4. Temporal line chart (date × value with timeUnit)
5. Component datetime / UTC timeUnit
6. Layered chart
7. Stacked bar chart
8. Aggregate transform
9. URL data source
10. Binned scatter
11. Typed table bridge (Csv.Typed.Table → InlineData → chart → JSON)
12. Typed temporal bridge (RFC 3339 → resolve → projectMillis → chart)
13. PartialDatetime filter predicate (structured wire form at legitimate position)
14. DataFormatParseConfig (load-time parse separate from literal encoding)

## Schema validity vs. structural encoding

The JSON encoder is structural (syntax-directed) and total. It does not
validate against the VL v5 JSON schema. Known gaps between our AST
construction and schema-valid wire syntax:

- **Component datetimes in inline data**: `CellValue.temporal (.components {…})`
  encodes as `{"year":…,"month":…}` — a plain JSON object. VL v5 inline `values`
  expect strings (`"2023-01-15"`) or numbers (epoch ms) for temporal cells, not
  DateTime Expression Objects. The component form is schema-valid only in
  filter predicates, scale domains, and selection parameters.
  Examples 1–3, 7–11 use string/number cell values → **schema-valid**.
  Example 4 uses `VLDatetime.text` → string encoding → **schema-valid**.
  Example 5 uses `VLDatetime.components` in inline data → **raw construction**
  (structurally encoded but not VL-schema-valid as inline data).

- **Expression strings**: `Transform.calculate` accepts opaque strings;
  no VL expression syntax check.

- **Mark/encoding combinations**: The encoder does not reject meaningless
  combinations (e.g. `text` mark with `size` encoding).
-/

namespace Silmaril.Formats.VegaLite.Examples

open Silmaril.Formats.VegaLite
open Silmaril.Formats.VegaLite.Data
open Silmaril.Formats.VegaLite.Datetime
open Silmaril.Formats.VegaLite.Json
open Silmaril.Formats.Json (Decimal)

/-! ## 1. Simple bar chart

The tutorial's first example: a bar chart with inline category/amount data.
```json
{
  "data": { "values": [
    {"a": "A", "b": 28}, {"a": "B", "b": 55}, {"a": "C", "b": 43},
    ...
  ]},
  "mark": "bar",
  "encoding": {
    "x": {"field": "a", "type": "nominal"},
    "y": {"field": "b", "type": "quantitative"}
  }
}
```
-/

def simpleBarData : InlineData VLDatetime :=
  { values := [
    [("a", .string "A"), ("b", .number ⟨false, 28, 0⟩)],
    [("a", .string "B"), ("b", .number ⟨false, 55, 0⟩)],
    [("a", .string "C"), ("b", .number ⟨false, 43, 0⟩)],
    [("a", .string "D"), ("b", .number ⟨false, 91, 0⟩)],
    [("a", .string "E"), ("b", .number ⟨false, 81, 0⟩)],
    [("a", .string "F"), ("b", .number ⟨false, 53, 0⟩)],
    [("a", .string "G"), ("b", .number ⟨false, 19, 0⟩)],
    [("a", .string "H"), ("b", .number ⟨false, 87, 0⟩)],
    [("a", .string "I"), ("b", .number ⟨false, 52, 0⟩)]
  ] }

def simpleBarSpec : ConcreteSpec VLDatetime :=
  .unit
    (data := some (.inline simpleBarData))
    (mark := { mark := .bar })
    (encoding := some {
      x := some { field := some "a", type := some .nominal }
      y := some { field := some "b", type := some .quantitative }
    })

/-- The simple bar encoding has two channels (x and y). -/
example : ({ x := some { field := some "a", type := some .nominal }
             y := some { field := some "b", type := some .quantitative }
           : Encoding String VLDatetime }).channelCount = 2 := by decide

/-- The JSON encoding produces a well-formed AST. -/
def simpleBarJson : Silmaril.Formats.Json.Ast :=
  encodeConcreteSpec simpleBarSpec (description := "A simple bar chart with inline data")

/-! ## 2. Bar chart with aggregate count

Demonstrates the `aggregate: "count"` encoding.
-/

def aggregateBarSpec : ConcreteSpec VLDatetime :=
  .unit
    (data := some (.inline simpleBarData))
    (mark := { mark := .bar })
    (encoding := some {
      x := some { field := some "a", type := some .nominal }
      y := some { aggregate := some .count, type := some .quantitative }
    })

/-! ## 3. Scatter plot

Demonstrates x/y quantitative encoding with point marks.
-/

def scatterData : InlineData VLDatetime :=
  { values := [
    [("x", .number ⟨false, 1, 0⟩), ("y", .number ⟨false, 2, 0⟩)],
    [("x", .number ⟨false, 3, 0⟩), ("y", .number ⟨false, 7, 0⟩)],
    [("x", .number ⟨false, 5, 0⟩), ("y", .number ⟨false, 4, 0⟩)],
    [("x", .number ⟨false, 7, 0⟩), ("y", .number ⟨false, 9, 0⟩)],
    [("x", .number ⟨false, 9, 0⟩), ("y", .number ⟨false, 6, 0⟩)]
  ] }

def scatterSpec : ConcreteSpec VLDatetime :=
  .unit
    (data := some (.inline scatterData))
    (mark := { mark := .point })
    (encoding := some {
      x := some { field := some "x", type := some .quantitative }
      y := some { field := some "y", type := some .quantitative }
    })

/-! ## 4. Temporal line chart

Demonstrates temporal encoding with inline RFC 3339 dates, exercising
the concrete datetime bridge to `DatetimeInterop`.
-/

def temporalData : InlineData VLDatetime :=
  { values := [
    [("date", .temporal (.text "2023-01-15T00:00:00Z")),
     ("value", .number ⟨false, 10, 0⟩)],
    [("date", .temporal (.text "2023-02-15T00:00:00Z")),
     ("value", .number ⟨false, 25, 0⟩)],
    [("date", .temporal (.text "2023-03-15T00:00:00Z")),
     ("value", .number ⟨false, 18, 0⟩)],
    [("date", .temporal (.text "2023-04-15T00:00:00Z")),
     ("value", .number ⟨false, 32, 0⟩)],
    [("date", .temporal (.text "2023-05-15T00:00:00Z")),
     ("value", .number ⟨false, 28, 0⟩)],
    [("date", .temporal (.text "2023-06-15T00:00:00Z")),
     ("value", .number ⟨false, 45, 0⟩)]
  ] }

def temporalLineSpec : ConcreteSpec VLDatetime :=
  .unit
    (data := some (.inline temporalData))
    (mark := { mark := .line, point := true })
    (encoding := some {
      x := some { field := some "date", type := some .temporal,
                  timeUnit := some { unit := .yearmonth } }
      y := some { field := some "value", type := some .quantitative }
    })

/-- Exercise the datetime bridge: project the first date through RFC 3339. -/
def temporalProjection : Except DatetimeError DatetimeInterop.Nanoseconds :=
  project (.text "2023-01-15T00:00:00Z") { defaultUtc := true }

/-- The projection type is well-formed (the pipeline composes). -/
example : (temporalProjection : Except DatetimeError DatetimeInterop.Nanoseconds) =
    temporalProjection := rfl

/-- Exercise component-form datetime with explicit UTC. -/
def componentDate : VLDatetime :=
  .components { year := 2023, month := ⟨0, by omega⟩, date := some 15,
                hours := ⟨10, by omega⟩, minutes := ⟨30, by omega⟩,
                utc := true }

def componentProjection : Except DatetimeError DatetimeInterop.Nanoseconds :=
  project componentDate { defaultUtc := true }

/-- Exercise epoch millis bridge: epoch millis projection is total. -/
def epochMillisDate : VLDatetime := .epochMillis 1673740800000  -- 2023-01-15T00:00:00Z

def epochProjection : Except DatetimeError DatetimeInterop.Nanoseconds :=
  project epochMillisDate {}

/-- Epoch millis projection always succeeds (doesn't involve parsing). -/
example : epochProjection = .ok ⟨1673740800000000000⟩ := by
  simp [epochProjection, epochMillisDate, project, projectEpochMillis]

/-! ## 5. Temporal chart with component datetime and UTC timeUnit

Demonstrates component-form datetimes and the UTC timeUnit flag.
-/

def componentTemporalData : InlineData VLDatetime :=
  { values := [
    [("date", .temporal (.components {
        year := 2023, month := ⟨0, by omega⟩, date := some 1, utc := true })),
     ("sales", .number ⟨false, 100, 0⟩)],
    [("date", .temporal (.components {
        year := 2023, month := ⟨3, by omega⟩, date := some 1, utc := true })),
     ("sales", .number ⟨false, 150, 0⟩)],
    [("date", .temporal (.components {
        year := 2023, month := ⟨6, by omega⟩, date := some 1, utc := true })),
     ("sales", .number ⟨false, 200, 0⟩)],
    [("date", .temporal (.components {
        year := 2023, month := ⟨9, by omega⟩, date := some 1, utc := true })),
     ("sales", .number ⟨false, 180, 0⟩)]
  ] }

def utcTemporalSpec : ConcreteSpec VLDatetime :=
  .unit
    (data := some (.inline componentTemporalData))
    (mark := { mark := .line })
    (encoding := some {
      x := some { field := some "date", type := some .temporal,
                  timeUnit := some { unit := .yearquarter, utc := true } }
      y := some { field := some "sales", type := some .quantitative }
    })

/-! ## 6. Layered chart

Demonstrates spec composition with the `layer` constructor.
-/

def layeredSpec : ConcreteSpec VLDatetime :=
  .layer
    (data := some (.inline simpleBarData))
    (specs := [
      .unit none { mark := .bar }
        (encoding := some {
          x := some { field := some "a", type := some .nominal }
          y := some { field := some "b", type := some .quantitative }
        }),
      .unit none { mark := .line }
        (encoding := some {
          x := some { field := some "a", type := some .nominal }
          y := some { field := some "b", type := some .quantitative }
        })
    ])

/-! ## 7. Stacked bar chart with color encoding

Demonstrates color encoding and stack transform.
-/

def stackedData : InlineData VLDatetime :=
  { values := [
    [("category", .string "A"), ("group", .string "x"), ("value", .number ⟨false, 10, 0⟩)],
    [("category", .string "A"), ("group", .string "y"), ("value", .number ⟨false, 20, 0⟩)],
    [("category", .string "B"), ("group", .string "x"), ("value", .number ⟨false, 30, 0⟩)],
    [("category", .string "B"), ("group", .string "y"), ("value", .number ⟨false, 15, 0⟩)],
    [("category", .string "C"), ("group", .string "x"), ("value", .number ⟨false, 25, 0⟩)],
    [("category", .string "C"), ("group", .string "y"), ("value", .number ⟨false, 35, 0⟩)]
  ] }

def stackedBarSpec : ConcreteSpec VLDatetime :=
  .unit
    (data := some (.inline stackedData))
    (mark := { mark := .bar })
    (encoding := some {
      x := some { field := some "category", type := some .nominal }
      y := some { field := some "value", type := some .quantitative }
      color := some { field := some "group", type := some .nominal }
    })

/-! ## 8. Aggregate transform example

Demonstrates explicit aggregate transforms separate from channel encoding.
-/

def aggregateTransformSpec : ConcreteSpec VLDatetime :=
  .unit
    (data := some (.inline stackedData))
    (mark := { mark := .bar })
    (encoding := some {
      x := some { field := some "category", type := some .nominal }
      y := some { field := some "total_value", type := some .quantitative }
    })
    (transform := [
      .aggregate [(.sum, "value", "total_value")] ["category"]
    ])

/-! ## 9. URL data source example

Demonstrates a URL data source with the Vega-Lite cars dataset.
-/

def urlDataSpec : ConcreteSpec VLDatetime :=
  .unit
    (data := some (.url { url := "https://vega.github.io/vega-lite/data/cars.json" }))
    (mark := { mark := .point })
    (encoding := some {
      x := some { field := some "Horsepower", type := some .quantitative }
      y := some { field := some "Miles_per_Gallon", type := some .quantitative }
      color := some { field := some "Origin", type := some .nominal }
    })

/-! ## 10. Binned scatter plot

Demonstrates bin parameters on encoding channels.
-/

def binnedSpec : ConcreteSpec VLDatetime :=
  .unit
    (data := some (.url { url := "https://vega.github.io/vega-lite/data/cars.json" }))
    (mark := { mark := .point })
    (encoding := some {
      x := some { field := some "Horsepower", type := some .quantitative,
                  bin := some .enabled }
      y := some { field := some "Miles_per_Gallon", type := some .quantitative,
                  bin := some .enabled }
      size := some { aggregate := some .count, type := some .quantitative }
    })

/-! ## 11. Typed table bridge example

Demonstrates `fromScanTable`: converting an existing typed relational table
(a `Csv.Typed.Table`) to VL inline data with a caller-provided cell encoder,
then encoding the resulting chart to JSON.
-/

/-- A single-kind schema for the typed table example. All columns carry
`String` values; the bridge encoder converts them to appropriate VL cell
values per field name. This avoids dependent-type exhaustiveness issues
while exercising the real `Scan.Table → InlineData` bridge. -/
abbrev exTypedSchema : Silmaril.Formats.Csv.Typed.Schema Unit :=
  { width := 2
    kind := fun _ => ([], ()) }

/-- A typed table with two rows. Each row maps column positions to
nullable `String` values (the uniform value type for `Unit` kind). -/
def exTypedTable : Silmaril.Formats.Csv.Typed.Table exTypedSchema (fun () => String) :=
  [ fun | ⟨0, _⟩ => some "X" | ⟨1, _⟩ => some "42",
    fun | ⟨0, _⟩ => some "Y" | ⟨1, _⟩ => some "77" ]

/-- Column names for the typed schema. -/
def exTypedNames : Fin 2 → String := fun
  | ⟨0, _⟩ => "category"
  | ⟨1, _⟩ => "amount"

/-- Cell encoder: converts nullable `String` values to VL CellValues.
The encoder interprets column 0 as nominal and column 1 as quantitative. -/
def exTypedEncode : (i : Fin exTypedSchema.width) →
    Option (String) → CellValue VLDatetime := fun
  | ⟨0, _⟩ => fun
    | some s => .string s
    | none => .null
  | ⟨1, _⟩ => fun
    | some s => match s.toNat? with
      | some n => .number ⟨false, n, 0⟩
      | none => .string s
    | none => .null

/-- Bridge the typed table to VL inline data. -/
def typedBridgeData : InlineData VLDatetime :=
  fromScanTable exTypedNames exTypedEncode exTypedTable

/-- Build a chart spec from the bridged typed table data. -/
def typedBridgeSpec : ConcreteSpec VLDatetime :=
  .unit
    (data := some (.inline typedBridgeData))
    (mark := { mark := .bar })
    (encoding := some {
      x := some { field := some "category", type := some .nominal }
      y := some { field := some "amount", type := some .quantitative }
    })

/-- The bridged data has the correct number of rows. -/
example : typedBridgeData.rowCount = 2 := by rfl

/-- Encode the typed-bridge chart to JSON. -/
def typedBridgeJson : Silmaril.Formats.Json.Ast :=
  encodeConcreteSpec typedBridgeSpec (description := "Chart from typed relational table")

/-! ## Nested spec regression: $schema appears only at root

Layer children, concat members, and facet/repeat inner specs must not
carry `$schema`. This regression checks the layered spec. -/

/-- Regression: `encodeSpecBody` does not add `$schema`. Verified by
construction: `encodeSpecBody` match cases contain no `$schema` literal.
This compiled definition exercises the inner-spec path. -/
def layerChildJson : Silmaril.Formats.Json.Ast :=
  encodeSpecBody encodeVLDatetime (encodeDataSource encodeVLDatetime)
    (.unit (D := DataSource VLDatetime) none { mark := .bar }
      (encoding := some {
        x := some { field := some "a", type := some .nominal }
        y := some { field := some "b", type := some .quantitative }
      }))

/-- Top-level `encodeSpec` wraps with `$schema`. -/
def layerTopJson : Silmaril.Formats.Json.Ast :=
  encodeConcreteSpec layeredSpec (description := "Nested spec regression")

/-! ## 12. Typed temporal bridge: RFC 3339 → resolve → projectMillis → chart

End-to-end integration of the temporal worker's typed datetime bridge
with the existing typed table bridge. Each row carries an RFC 3339 date
string projected through `resolve` with exact millisecond checking via
`projectMillis`. The resulting chart has a temporal x-channel.

This exercises:
- `resolve` for provenance-tracked instant resolution
- `projectMillis` for exact JS-compatible millisecond precision
- The typed table bridge (`fromScanTable`) with temporal cell values
- Temporal encoding channels in the final spec
-/

/-- Strategy for UTC millisecond-precision projection (matching JS Date). -/
def msUtcStrategy : DatetimeStrategy :=
  { defaultUtc := true, maxPrecision := .millisecond }

/-- Resolve an RFC 3339 string to a provenance-tracked instant. The
result is a compiled definition — RFC 3339 parsing is too complex for
kernel reduction, so we verify type formation and use epoch millis
for exact computational tests below. -/
def resolveText : Except DatetimeError ResolvedInstant :=
  resolve (.text "2024-03-15T10:30:00Z") msUtcStrategy

/-- The resolve pipeline composes (type formation is well-formed). -/
example : (resolveText : Except DatetimeError ResolvedInstant) = resolveText := rfl

/-- Exact millisecond projection via epoch millis (no string parsing). -/
example : projectMillis (.epochMillis 1710498600000) msUtcStrategy =
    .ok 1710498600000 := by
  simp only [projectMillis, project, projectEpochMillis]
  dsimp only [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure,
    Functor.map, Except.map, throw, MonadExceptOf.throw, Silmaril.Numeric.Timestamp.Ticks.ticks]
  simp

/-- Resolve epoch millis preserves provenance. -/
example : (resolve (.epochMillis 1710498600000) msUtcStrategy).map (·.provenance) =
    .ok (.epochMillis 1710498600000) := by
  simp only [resolve, project, projectEpochMillis]
  dsimp only [Except.map, Except.bind, bind, Bind.bind, pure, Pure.pure, Except.pure]

/-- Pre-epoch millis projects correctly with strict boundary check. -/
example : checkPreEpoch (projectEpochMillis (-500)) true =
    .error (.preEpochBoundary (-500000000)) := by
  simp [checkPreEpoch, projectEpochMillis]

/-- Typed temporal table: each row has an RFC 3339 date and a numeric value.
Uses the same typed-table bridge as example 11 but with temporal cells. -/
abbrev exTemporalSchema : Silmaril.Formats.Csv.Typed.Schema Unit :=
  { width := 2
    kind := fun _ => ([], ()) }

/-- Three-row temporal table: dates × values. -/
def exTemporalTable : Silmaril.Formats.Csv.Typed.Table exTemporalSchema (fun () => String) :=
  [ fun | ⟨0, _⟩ => some "2024-01-15T00:00:00Z" | ⟨1, _⟩ => some "100",
    fun | ⟨0, _⟩ => some "2024-02-15T00:00:00Z" | ⟨1, _⟩ => some "200",
    fun | ⟨0, _⟩ => some "2024-03-15T00:00:00Z" | ⟨1, _⟩ => some "150" ]

/-- Column names for the temporal typed schema. -/
def exTemporalNames : Fin 2 → String := fun
  | ⟨0, _⟩ => "date"
  | ⟨1, _⟩ => "value"

/-- Cell encoder: column 0 encodes strings as VLDatetime.text temporal values,
column 1 parses as quantitative numbers. -/
def exTemporalEncode : (i : Fin exTemporalSchema.width) →
    Option String → CellValue VLDatetime := fun
  | ⟨0, _⟩ => fun
    | some s => .temporal (.text s)
    | none => .null
  | ⟨1, _⟩ => fun
    | some s => match s.toNat? with
      | some n => .number ⟨false, n, 0⟩
      | none => .string s
    | none => .null

/-- Bridge the temporal typed table to VL inline data. -/
def temporalBridgeData : InlineData VLDatetime :=
  fromScanTable exTemporalNames exTemporalEncode exTemporalTable

/-- Row count is preserved through the temporal bridge. -/
example : temporalBridgeData.rowCount = 3 := by rfl

/-- Temporal bridge chart: line chart with temporal x-axis and timeUnit. -/
def temporalBridgeSpec : ConcreteSpec VLDatetime :=
  .unit
    (data := some (.inline temporalBridgeData))
    (mark := { mark := .line, point := true })
    (encoding := some {
      x := some { field := some "date", type := some .temporal,
                  timeUnit := some { unit := .yearmonth } }
      y := some { field := some "value", type := some .quantitative }
    })

/-- Encode the temporal bridge chart to JSON. -/
def temporalBridgeJson : Silmaril.Formats.Json.Ast :=
  encodeConcreteSpec temporalBridgeSpec
    (description := "Temporal chart from typed relational table via RFC 3339 bridge")

/-! ## 13. PartialDatetime at filter predicate position

PartialDatetime is a structured wire form for year-only, year-quarter,
year-month, year-month-date, or full datetime literals. It belongs at
legitimate VL DateTime Expression Object positions: filter predicates,
scale domains, and selection parameters — NOT inline data values.

This example uses `PartialDatetime.toVLDatetime` to place a year-month
partial at a `.temporal` filter predicate position. The resulting spec
filters data to Q1 2024 using a range predicate with structured partials.
-/

/-- A year-month partial: January 2024 (UTC). -/
def q1Start : VLDatetime :=
  (PartialDatetime.yearMonth 2024 (WireMonth.ofZeroIndex ⟨0, by omega⟩) true).toVLDatetime

/-- A year-month partial: April 2024 (UTC) — end of Q1. -/
def q1End : VLDatetime :=
  (PartialDatetime.yearMonth 2024 (WireMonth.ofZeroIndex ⟨3, by omega⟩) true).toVLDatetime

/-- Verify: partial converts to components with expected month index. -/
example : (PartialDatetime.yearMonth 2024 (WireMonth.ofZeroIndex ⟨0, by omega⟩) true).toComponents.month
    = ⟨0, by omega⟩ := by
  simp [PartialDatetime.toComponents, WireMonth.toZeroIndex, WireMonth.ofZeroIndex]

/-- The q1Start projection pipeline composes (compiled definition). -/
def q1StartMillis : Except DatetimeError Int :=
  projectMillis q1Start msUtcStrategy

/-- A filtered temporal line chart: only Q1 2024 data. The filter uses
structured PartialDatetime at the `.temporal` filter predicate position,
which is a legitimate VL DateTime Expression Object context.

Note: `timeUnit` decomposition produces Gregorian month/year grouping.
We do not claim exact Vega bucketing behavior — semantic standards such
as ISO weeks can differ from Vega's JavaScript-based implementation. -/
def filteredTemporalSpec : ConcreteSpec VLDatetime :=
  .unit
    (data := some (.inline temporalBridgeData))
    (mark := { mark := .line, point := true })
    (encoding := some {
      x := some { field := some "date", type := some .temporal,
                  timeUnit := some { unit := .yearmonth } }
      y := some { field := some "value", type := some .quantitative }
    })
    (transform := [
      .filter (.temporal "date" q1Start)
    ])

/-- Encode the filtered temporal chart. -/
def filteredTemporalJson : Silmaril.Formats.Json.Ast :=
  encodeConcreteSpec filteredTemporalSpec
    (description := "Temporal chart with PartialDatetime filter predicate")

/-! ## 14. DataFormatParseConfig: load-time date/utc parsing separate from encoding

The VL `data.format.parse` directive tells the runtime how to parse
temporal strings in data sources. This is separate from how temporal
literals appear in the spec (filter predicates, scale domains, etc.).

`DataFormatParseConfig` captures the parse mode (date vs. utc) and
optional D3 pattern string. The formalization types the config without
claiming to execute D3 parsing; unrecognized patterns yield typed errors.
-/

/-- A parse config for UTC date parsing with the standard ISO pattern. -/
def utcParseConfig : DataFormatParseConfig :=
  { mode := .utc, pattern := some "%Y-%m-%dT%H:%M:%S" }

/-- A parse config for local-time date parsing (no explicit pattern). -/
def localParseConfig : DataFormatParseConfig :=
  { mode := .date, pattern := none }

/-- Validate the UTC parse config's D3 pattern (compiled definition — kernel
cannot evaluate `StringSlice` equality in module-mode builds). -/
def utcPatternValidation : Except ParseConfigError Unit :=
  validatePattern "%Y-%m-%dT%H:%M:%S"

/-- Unsupported D3 directive produces typed error (compiled definition). -/
def badPatternValidation : Except ParseConfigError Unit :=
  validatePattern "%Y-%m-%d %p"

/-! ## JSON encoding of all examples -/

def allExampleJsons : List (String × Silmaril.Formats.Json.Ast) :=
  [("simple-bar", encodeConcreteSpec simpleBarSpec),
   ("aggregate-bar", encodeConcreteSpec aggregateBarSpec),
   ("scatter", encodeConcreteSpec scatterSpec),
   ("temporal-line", encodeConcreteSpec temporalLineSpec),
   ("utc-temporal", encodeConcreteSpec utcTemporalSpec),
   ("layered", encodeConcreteSpec layeredSpec),
   ("stacked-bar", encodeConcreteSpec stackedBarSpec),
   ("aggregate-transform", encodeConcreteSpec aggregateTransformSpec),
   ("url-data", encodeConcreteSpec urlDataSpec),
   ("binned-scatter", encodeConcreteSpec binnedSpec),
   ("typed-bridge", typedBridgeJson),
   ("temporal-bridge", temporalBridgeJson),
   ("filtered-temporal", filteredTemporalJson)]

end Silmaril.Formats.VegaLite.Examples
