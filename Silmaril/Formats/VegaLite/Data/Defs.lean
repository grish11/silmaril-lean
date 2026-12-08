module

public import Silmaril.Formats.VegaLite.Defs
public import Silmaril.Formats.Csv.Typed.Defs

/-! # Vega-Lite data sources and tabular connection

Data in Vega-Lite comes from inline values, URLs, or named datasets.
This module defines the source alternatives and connects inline tabular
data to the existing typed relational formalization.

**Design.** Logical rows are separated from source/loading concerns:
`InlineData` carries typed row values; `DataSource` names the alternatives.
The `TabularBridge` connects inline rows to `Silmaril.Formats.Csv.Typed`
schemas and codecs for wire-format interop.

§ <https://vega.github.io/vega-lite/docs/data.html>
-/

@[expose] public section

namespace Silmaril.Formats.VegaLite.Data

open Silmaril.Formats (Csv Json)

/-- A single cell value in an inline data row. The `temporal` constructor
carries the caller's chosen datetime representation; the core treats it
opaquely and the JSON/datetime modules provide the concrete bridge. -/
inductive CellValue (Temporal : Type) where
  | number (value : Json.Decimal)
  | string (value : String)
  | bool (value : Bool)
  | null
  | temporal (value : Temporal)
  deriving DecidableEq, Repr

/-- A single row of inline data: an ordered list of field name/value pairs.
Field names are strings; values are `CellValue`. -/
abbrev InlineRow (Temporal : Type) := List (String × CellValue Temporal)

/-- Inline tabular data: column names inferred from the first row. -/
structure InlineData (Temporal : Type) where
  values : List (InlineRow Temporal)
  deriving Repr

/-- URL source with optional format specification. -/
structure UrlData where
  url : String
  format : Option DataFormat := none
  deriving DecidableEq, Repr

/-- Data format types recognized by Vega-Lite. -/
inductive DataFormat where
  | json (property : Option String := none)
  | csv
  | tsv
  | dsv (delimiter : Char)
  | topojson (feature : Option String := none) (mesh : Option String := none)
  deriving DecidableEq, Repr

/-- Named data source: a reference to a dataset registered with the runtime. -/
structure NamedData where
  name : String
  deriving DecidableEq, Repr

/-- Data source alternatives following Vega-Lite's data property. -/
inductive DataSource (Temporal : Type) where
  | inline (data : InlineData Temporal)
  | url (source : UrlData)
  | named (source : NamedData)
  deriving Repr

/-- A concrete `Spec` using `String` fields and `DataSource` data. -/
abbrev ConcreteSpec (Temporal : Type) := Spec String (DataSource Temporal) Temporal

/-- Extract field names from inline data (from the first row's keys). -/
def InlineData.fieldNames (data : InlineData Temporal) : List String :=
  match data.values with
  | [] => []
  | row :: _ => row.map Prod.fst

/-- The number of rows in inline data. -/
def InlineData.rowCount (data : InlineData Temporal) : Nat := data.values.length

/-- The arity (number of fields) suggested by the first row. -/
def InlineData.arity (data : InlineData Temporal) : Nat :=
  match data.values with
  | [] => 0
  | row :: _ => row.length

/-- A well-formed inline dataset has consistent arity across all rows. -/
def InlineData.ConsistentArity (data : InlineData Temporal) : Prop :=
  ∀ row ∈ data.values, row.length = data.arity

/-- Convert a `CellValue` to a JSON scalar, using the caller's temporal
encoding for temporal values. -/
def CellValue.toJsonScalar (toJsonTemporal : Temporal → Json.Scalar Json.Decimal)
    (cell : CellValue Temporal) : Json.Scalar Json.Decimal :=
  match cell with
  | .number d => some (.number d)
  | .string s => some (.string (Json.stringUnits s))
  | .bool b => some (.bool b)
  | .null => none
  | .temporal t => toJsonTemporal t

/-- Look up a field value in a row by name. -/
def lookupField (row : InlineRow Temporal) (field : String) : Option (CellValue Temporal) :=
  (row.find? (·.1 == field)).map Prod.snd

section TabularBridge

/-! ## Bridge to existing typed tabular formalization

The bridge connects Vega-Lite inline data to `Silmaril.Formats.Csv.Typed`
through cell codecs. Each column kind maps a cell value to/from the typed
CSV representation. This is a structural connection, not a renderer. -/

/-- Column kinds for the Vega-Lite tabular bridge. -/
inductive VLColumnKind where
  | number | string | boolean
  deriving DecidableEq, Repr

/-- The value type associated with each column kind. -/
def VLColumnKind.ValueType : VLColumnKind → Type
  | .number => Json.Decimal
  | .string => String
  | .boolean => Bool

/-- A column in the VL tabular bridge: name and kind. -/
abbrev VLColumn := Csv.Field × VLColumnKind

/-- The typed schema for a VL table. -/
abbrev VLSchema (n : Nat) := Fin n → VLColumn

end TabularBridge

end Silmaril.Formats.VegaLite.Data
