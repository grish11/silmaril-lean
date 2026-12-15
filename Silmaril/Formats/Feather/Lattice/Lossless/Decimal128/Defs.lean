module

public import Silmaril.Formats.Feather.V2.Decimal128.Mixed.Dispatch.Defs
public import Silmaril.Formats.Feather.Lattice.Lossless.Temporal.Duration.Defs

/-! An all-nullable ordered Scan for bounded mixed Decimal128 files.
The [IPC decimal parameters](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L225-L239)
belong to the field type. Cells hold signed coefficients without
rescaling. Companion kinds reuse the mixed Duration observation. -/

@[expose] public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.Decimal128

open Silmaril.Relational
open V2.Decimal128.Mixed (Field Kind Raw)
open V2.Decimal128.Mixed.File (Batch)

def Value : Kind → Type
  | .decimal _ => Int
  | .other k => Temporal.Duration.Value k

abbrev Observation := Scan.Observation String Value

def schema (fs : List Field) : Scan.Schema String Kind :=
  ⟨fs.length, fun i => (fs[i].name, fs[i].kind)⟩

/-- Require both parameters even when the column is empty or all null. -/
def slots? : (k : Kind) → Raw → Option (List (Option (Value k)))
  | .decimal u, .decimal v xs => if u = v then some xs else none
  | .other k, .other x => Temporal.Duration.slots? k x
  | _, _ => none

def Shape (rows : Nat) (f : Field) (x : Raw) : Prop :=
  ∃ xs, slots? f.kind x = some xs ∧ xs.length = rows

/-- Test the declared precision on a complete logical column. Other
kinds keep their own validity rules and incur no decimal check. -/
def InPrecision : (k : Kind) → List (Option (Value k)) → Prop
  | .decimal p, xs => V2.Decimal128.FitsPrecision p xs
  | .other _, _ => True

def height (bs : List Batch) : Nat := (bs.map Batch.rows).sum

/-- Used only with a positional Shape witness for every input batch. -/
def flat (fs : List Field) (bs : List Batch) (i : Fin fs.length) :
    List (Option (Value fs[i].kind)) :=
  bs.flatMap fun b => (b.values[i.val]?.bind (slots? fs[i].kind)).getD []

/-- Only Scan concatenates batches. Exact widths, types and lengths
are required even at empty batches. Height survives zero width. -/
def Represents (fs : List Field) (bs : List Batch) (x : Observation) : Prop :=
  (∀ b ∈ bs, List.Forall₂ (Shape b.rows) fs b.values ∧ b.valid .physical) ∧
  ∃ c : Scan.Columns (schema fs) Value,
    c.rowCount = height bs ∧ c.values = flat fs bs ∧ x = .ofColumns (schema fs) c

/-- The native table keeps one result per batch. Observes inverts the
companion conversions and retains each decimal tag and coefficient. -/
def Native (out : V2.Decimal128.Mixed.File.Table) (x : Observation) : Prop :=
  ∃ bs : List Batch, List.Forall₂ (fun b r => r.fields = out.fields ∧ r.rowCount = b.rows ∧
    List.Forall₂ V2.Decimal128.Mixed.Observes b.values r.columns) bs out.batches ∧
    Represents out.fields bs x

open V2.Decimal128.Mixed

/-- Given independent physical membership, these are the remaining
aggregate, record-local and present-value checks. -/
def Admitted (mode : File.Mode) (limits : V2.Temporal.Date64.Mixed.Dispatch.Limits) (input : KBytes)
    (ix : File.Index) (es : List Dispatch.Entry) : Prop :=
  File.Budget limits.observation ix (Dispatch.totalRows es) ∧
  (∀ e ∈ es, Dispatch.LocalFits limits input e) ∧ ∀ e ∈ es, e.batch.valid mode

end Silmaril.Formats.Feather.Lattice.Lossless.Decimal128
