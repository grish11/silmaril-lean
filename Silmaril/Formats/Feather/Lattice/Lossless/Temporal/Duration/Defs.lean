module

public import Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed.Dispatch.Defs
public import Silmaril.Formats.Feather.Lattice.Lossless.Temporal.Time.Defs

/-! An all-nullable Scan for the bounded mixed Duration file profile.
The [IPC Duration binding](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/cpp/src/arrow/type.h#L1891-L1905)
uses signed INT64 counts in the declared unit. Companions use the
existing mixed Time cell types. -/

@[expose] public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.Temporal.Duration

open Silmaril.Relational
open V2.Temporal.Duration.Mixed (Field Kind Raw)
open V2.Temporal.Duration.Mixed.File (Batch)

def Value : Kind → Type
  | .duration _ => Int64
  | .other k => Time.Value k

abbrev Observation := Scan.Observation String Value

def schema (fs : List Field) : Scan.Schema String Kind :=
  ⟨fs.length, fun i => (fs[i].name, fs[i].kind)⟩

/-- Even a zero-row Duration column must match the exact declared unit. -/
def slots? : (k : Kind) → Raw → Option (List (Option (Value k)))
  | .duration u, .duration v xs => if u = v then some xs else none
  | .other k, .other x => Time.slots? k x
  | _, _ => none

def Fits (rows : Nat) (f : Field) (x : Raw) : Prop :=
  ∃ xs, slots? f.kind x = some xs ∧ xs.length = rows

def height (bs : List Batch) : Nat := (bs.map Batch.rows).sum

/-- Used only with a positional Fits witness for every input batch. -/
def flat (fs : List Field) (bs : List Batch) (i : Fin fs.length) :
    List (Option (Value fs[i].kind)) :=
  bs.flatMap fun b => (b.values[i.val]?.bind (slots? fs[i].kind)).getD []

/-- Only Scan concatenates batches. Exact widths, types and lengths
are required even at empty batches. Height survives zero width. -/
def Represents (fs : List Field) (bs : List Batch) (x : Observation) : Prop :=
  (∀ b ∈ bs, List.Forall₂ (Fits b.rows) fs b.values ∧ b.valid) ∧
  ∃ c : Scan.Columns (schema fs) Value,
    c.rowCount = height bs ∧ c.values = flat fs bs ∧ x = .ofColumns (schema fs) c

/-- Every native civil date must correspond to a signed payload in
its own unit. An unrepresentable present date cannot become a null. -/
def Native (out : V2.Temporal.Duration.Mixed.File.Table) (x : Observation) : Prop :=
  ∃ bs : List Batch, List.Forall₂ (fun b r => r.fields = out.fields ∧ r.rowCount = b.rows ∧
    List.Forall₂ V2.Temporal.Duration.Mixed.Observes b.values r.columns) bs out.batches ∧
    Represents out.fields bs x

open V2.Temporal.Duration.Mixed

/-- Given independent physical membership, these are the remaining
aggregate, record-local and present-value checks. -/
def Admitted (limits : V2.Temporal.Date64.Mixed.Dispatch.Limits) (input : KBytes)
    (ix : File.Index) (es : List Dispatch.Entry) : Prop :=
  File.Budget limits.observation ix (Dispatch.totalRows es) ∧
  (∀ e ∈ es, Dispatch.LocalFits limits input e) ∧ ∀ e ∈ es, e.batch.valid

end Silmaril.Formats.Feather.Lattice.Lossless.Temporal.Duration
