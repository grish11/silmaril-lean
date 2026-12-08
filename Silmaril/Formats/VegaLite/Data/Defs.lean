module

public import Silmaril.Formats.VegaLite.Defs
public import Silmaril.Formats.Csv.Typed.Defs

/-! # Vega-Lite data sources and tabular connection

Data in Vega-Lite comes from inline values, URLs, or named datasets.
This module defines the source alternatives and connects inline tabular
data to the existing typed relational formalization through
`Silmaril.Formats.Csv.Typed`.

**Design.** Logical rows are separated from source/loading concerns:
`InlineData` carries typed row values; `DataSource` names the alternatives.
The tabular bridge connects VL column kinds to the existing `Csv.Typed`
schemas and codecs for wire-format interop.

§ <https://vega.github.io/vega-lite/docs/data.html>
-/

@[expose] public section

namespace Silmaril.Formats.VegaLite.Data

/-- A single cell value in an inline data row. The `temporal` constructor
carries the caller's chosen datetime representation; the core treats it
opaquely and the JSON/datetime modules provide the concrete bridge. -/
inductive CellValue (Temporal : Type) where
  | number (value : Silmaril.Formats.Json.Decimal)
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

/-- Data format types recognized by Vega-Lite. -/
inductive DataFormat where
  | json (property : Option String := none)
  | csv
  | tsv
  | dsv (delimiter : Char)
  | topojson (feature : Option String := none) (mesh : Option String := none)
  deriving DecidableEq, Repr

/-- URL source with optional format specification. -/
structure UrlData where
  url : String
  format : Option DataFormat := none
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

variable {Temporal : Type} in
/-- Extract field names from inline data (from the first row's keys). -/
def InlineData.fieldNames (data : InlineData Temporal) : List String :=
  match data.values with
  | [] => []
  | row :: _ => row.map Prod.fst

variable {Temporal : Type} in
/-- The number of rows in inline data. -/
def InlineData.rowCount (data : InlineData Temporal) : Nat := data.values.length

variable {Temporal : Type} in
/-- The arity (number of fields) suggested by the first row. -/
def InlineData.arity (data : InlineData Temporal) : Nat :=
  match data.values with
  | [] => 0
  | row :: _ => row.length

variable {Temporal : Type} in
/-- A well-formed inline dataset has consistent arity across all rows. -/
def InlineData.ConsistentArity (data : InlineData Temporal) : Prop :=
  ∀ row ∈ data.values, row.length = data.arity

variable {Temporal : Type} in
/-- Convert a `CellValue` to a JSON scalar, using the caller's temporal
encoding for temporal values. -/
def CellValue.toJsonScalar
    (toJsonTemporal : Temporal → Silmaril.Formats.Json.Scalar Silmaril.Formats.Json.Decimal)
    (cell : CellValue Temporal) : Silmaril.Formats.Json.Scalar Silmaril.Formats.Json.Decimal :=
  match cell with
  | .number d => some (.number d)
  | .string s => some (.string (Silmaril.Formats.Json.stringUnits s))
  | .bool b => some (.bool b)
  | .null => none
  | .temporal t => toJsonTemporal t

variable {Temporal : Type} in
/-- Look up a field value in a row by name. -/
def lookupField (row : InlineRow Temporal) (field : String) : Option (CellValue Temporal) :=
  (row.find? (·.1 == field)).map Prod.snd

/-! ## Bridge to existing typed tabular formalization

The bridge connects Vega-Lite inline data to `Silmaril.Formats.Csv.Typed`
through cell codecs. Each column kind maps a cell value to/from the typed
nullable representation. -/

/-- Column kinds for the Vega-Lite tabular bridge. These map to the VL
measurement types that have a natural scalar representation: quantitative
(decimal numbers), nominal/ordinal (strings), and boolean. Temporal values
are handled separately through the datetime bridge. -/
inductive VLColumnKind where
  | number | string | boolean
  deriving DecidableEq, Repr

/-- The value type associated with each column kind. -/
def VLColumnKind.ValueType : VLColumnKind → Type
  | .number => Silmaril.Formats.Json.Decimal
  | .string => String
  | .boolean => Bool

/-- Errors that can occur during tabular conversion. -/
inductive TabularError where
  | emptyData
  | inconsistentArity (expected actual : Nat)
  | fieldMissing (name : String) (rowIndex : Nat)
  | typeMismatch (field : String) (expected : VLColumnKind) (rowIndex : Nat)
  deriving DecidableEq, Repr

/-- A VL column declaration: a field name and its kind. -/
structure VLColumnDecl where
  name : String
  kind : VLColumnKind
  deriving DecidableEq, Repr

/-- A declared schema is an ordered list of column declarations. -/
abbrev VLSchemaDecl := List VLColumnDecl

variable {Temporal : Type} in
/-- Convert a VL cell value to a typed nullable value for a given column kind.
Returns `none` for null; returns an error for type mismatches. -/
def convertCell (cell : CellValue Temporal) (kind : VLColumnKind) (field : String) (rowIdx : Nat) :
    Except TabularError (Option (VLColumnKind.ValueType kind)) :=
  match kind, cell with
  | _, .null => .ok none
  | .number, .number d => .ok (some d)
  | .string, .string s => .ok (some s)
  | .boolean, .bool b => .ok (some b)
  | k, _ => .error (.typeMismatch field k rowIdx)

variable {Temporal : Type} in
/-- Convert an inline row to a typed nullable row for a declared schema.
Looks up each field by name and converts it. -/
def convertRow (schema : VLSchemaDecl) (row : InlineRow Temporal) (rowIdx : Nat) :
    Except TabularError (List (Σ kind : VLColumnKind, Option (VLColumnKind.ValueType kind))) :=
  schema.mapM fun col => do
    match lookupField row col.name with
    | none => .error (.fieldMissing col.name rowIdx)
    | some cell =>
      let val ← convertCell cell col.kind col.name rowIdx
      return ⟨col.kind, val⟩

variable {Temporal : Type} in
/-- Convert inline data to a list of typed nullable rows under a declared schema.
This is the main bridge from VL inline data to the relational formalization. -/
def convertInlineData (schema : VLSchemaDecl) (data : InlineData Temporal) :
    Except TabularError (List (List (Σ kind : VLColumnKind, Option (VLColumnKind.ValueType kind)))) :=
  data.values.mapM fun row => convertRow schema row 0

/-- A cell codec for VL string columns over CSV byte fields. Encodes strings
as their UTF-8 bytes and decodes them back. -/
def stringCellCodec : Silmaril.Formats.Csv.Typed.CellCodec String where
  print s := some s.toUTF8.toList
  parse bs := String.fromUTF8? ⟨bs.toArray⟩

/-- A cell codec for VL boolean columns over CSV byte fields. -/
def boolCellCodec : Silmaril.Formats.Csv.Typed.CellCodec Bool where
  print
    | true => some [0x74, 0x72, 0x75, 0x65]       -- "true"
    | false => some [0x66, 0x61, 0x6C, 0x73, 0x65] -- "false"
  parse
    | [0x74, 0x72, 0x75, 0x65] => some true
    | [0x66, 0x61, 0x6C, 0x73, 0x65] => some false
    | _ => none

/-- The cell codec for a given VL column kind, connecting to `Csv.Typed.CellCodec`. -/
def vlCellCodec :
    (kind : VLColumnKind) → Silmaril.Formats.Csv.Typed.CellCodec (VLColumnKind.ValueType kind)
  | .string => stringCellCodec
  | .boolean => boolCellCodec
  | .number => {
      print := fun d =>
        let sign := if d.negative && d.coefficient != 0 then [0x2D] else []
        let digits := if d.coefficient = 0 then [0x30]
                      else d.coefficient.repr.toList.map (·.toUInt8)
        some (sign ++ digits)
      parse := fun bs =>
        match String.fromUTF8? ⟨bs.toArray⟩ with
        | none => none
        | some s =>
          let chars := s.toList
          let (neg, digits) := match chars with
            | '-' :: rest => (true, rest)
            | '+' :: rest => (false, rest)
            | _ => (false, chars)
          if digits.all Char.isDigit && !digits.isEmpty then
            some ⟨neg, digits.foldl (fun acc c => acc * 10 + (c.toNat - 48)) 0, 0⟩
          else none
    }

end Silmaril.Formats.VegaLite.Data
