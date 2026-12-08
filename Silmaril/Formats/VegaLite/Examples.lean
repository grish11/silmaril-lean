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
5. Layered chart
6. Stacked bar chart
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

/-- The simple bar spec references exactly two fields. -/
example : (simpleBarSpec.match_1 (motive := fun _ => _) ·).elim
    (fun _ _ enc _ _ _ _ _ =>
      enc.map Encoding.fields |>.getD [] |>.length)
    (fun _ _ _ _ _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
    (fun _ _ _ _ => 0) (fun _ _ _ => 0) = 2 := by native_decide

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

/-- The projection succeeds for a valid RFC 3339 timestamp. -/
example : temporalProjection.isOk = true := by native_decide

/-- Exercise epoch-day extraction for timeUnit grouping. -/
def firstDateEpochDay : Except DatetimeError Int :=
  utcEpochDay "2023-01-15T00:00:00Z"

example : firstDateEpochDay = .ok 19372 := by native_decide

/-- Exercise component-form datetime with explicit UTC. -/
def componentDate : VLDatetime :=
  .components { year := 2023, month := ⟨0, by omega⟩, date := some 15,
                hours := ⟨10, by omega⟩, minutes := ⟨30, by omega⟩,
                utc := true }

def componentProjection : Except DatetimeError DatetimeInterop.Nanoseconds :=
  project componentDate { defaultUtc := true }

example : componentProjection.isOk = true := by native_decide

/-- Exercise epoch millis bridge. -/
def epochMillisDate : VLDatetime := .epochMillis 1673740800000  -- 2023-01-15T00:00:00Z

def epochProjection : Except DatetimeError DatetimeInterop.Nanoseconds :=
  project epochMillisDate {}

example : epochProjection = .ok ⟨1673740800000000000⟩ := by native_decide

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
   ("binned-scatter", encodeConcreteSpec binnedSpec)]

end Silmaril.Formats.VegaLite.Examples
