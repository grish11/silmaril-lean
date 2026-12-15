module

public import Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Dispatch.Defs
public import Silmaril.Semantics.Relational.Scan.Defs

/-! An all-nullable instance of the ordered Scan for mixed IPC V5.
[V1 DateMetadata](https://github.com/apache/arrow/blob/729a7689fd87572e6a14ad36f19cd579a8b8d9c5/cpp/src/arrow/ipc/feather.cc#L347-L348)
denotes DATE32. The [IPC Date unit](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L241-L254)
distinguishes DAY from MILLISECOND (the default). Keep that unit in
the schema and the signed word in the cell. Even equal civil dates
need not have equal typed observations. -/

@[expose] public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.Temporal.Date64

open Silmaril.Relational
open Arrow.SchemaReader (Field FieldType)
open V2.Temporal.Date64.Mixed (Raw)
open V2.Temporal.Date64.Mixed.File (Batch)

/-- Timestamp counts retain their unit and annotation in the field type. -/
def Value : FieldType → Type
  | .date .day | .primitive .int32 => Int32
  | .date .millisecond => Int64
  | .timestamp .. => Int
  | .primitive .utf8 => String

abbrev Observation := Scan.Observation String Value

def schema (fs : List Field) : Scan.Schema String FieldType :=
  ⟨fs.length, fun i => (fs[i].name, fs[i].type)⟩

/-- A mismatched tag is distinct from a matching zero-row column. -/
def slots? : (k : FieldType) → Raw → Option (List (Option (Value k)))
  | .date .day, .days xs => some xs
  | .date .millisecond, .millis xs => some xs
  | .primitive .int32, .mixed (.int32 xs) => some xs
  | .primitive .utf8, .mixed (.utf8 xs) => some xs
  | .timestamp .., .mixed (.timestamp xs) => some xs
  | _, _ => none

def Fits (rows : Nat) (f : Field) (x : Raw) : Prop :=
  ∃ xs, slots? f.type x = some xs ∧ xs.length = rows

def height (bs : List Batch) : Nat := (bs.map Batch.rows).sum

/-- Used only with a positional Fits witness for every input batch. -/
def flat (fs : List Field) (bs : List Batch) (i : Fin fs.length) :
    List (Option (Value fs[i].type)) :=
  bs.flatMap fun b => (b.values[i.val]?.bind (slots? fs[i].type)).getD []

/-- Only Scan concatenates batches. Exact widths, types and lengths
are required even at empty batches. Height survives zero width. -/
def Represents (fs : List Field) (bs : List Batch) (x : Observation) : Prop :=
  (∀ f ∈ fs, f.nullable = true) ∧
  (∀ b ∈ bs, List.Forall₂ (Fits b.rows) fs b.values ∧ V2.Temporal.Date64.Mixed.Aligned b.values) ∧
  ∃ c : Scan.Columns (schema fs) Value,
    c.rowCount = height bs ∧ c.values = flat fs bs ∧ x = .ofColumns (schema fs) c

/-- Every native civil date must correspond to a signed payload in
its own unit. An unrepresentable present date cannot become a null. -/
def Native (out : V2.Temporal.Date64.Mixed.File.Table) (x : Observation) : Prop :=
  ∃ bs : List Batch, List.Forall₂ (fun b r => r.schema = out.schema ∧ r.rowCount = b.rows ∧
    List.Forall₂ V2.Temporal.Date64.Mixed.Observes b.values r.columns) bs out.batches ∧
    Represents out.schema.fields bs x

end Silmaril.Formats.Feather.Lattice.Lossless.Temporal.Date64
