module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer.Defs

/-! Opt-in transport of complete DELTA_BYTE_ARRAY source events to V5 Binary.
The shared positional writer receives every original column and group. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Ipc

open Silmaril.Relational
open Arrow.RecursiveSchema.Binary hiding Schema
open V2Plain

def physical (s : Schema) : Scan.Schema String WholeFile.Kind :=
  ⟨s.width, fun i => ((s.kind i).1, .byteArray (s.kind i).2)⟩

def allFields (s : Schema) : Scan.Projection (physical s) := ⟨s.width, id⟩

variable {s : Schema}

def columns (g : Scan.Columns s Cell) : Scan.Columns (physical s) WholeFile.Value :=
  ⟨g.rowCount, g.values, g.length_eq⟩

def schema (s : Schema) := Binary.schema (allFields s)

def row (r : Scan.Row s Cell) : Arrow.RecursiveSchema.Binary.Rows.Row :=
  List.ofFn fun i => (r i).map fun xs => .binary xs.toList

def batch (g : Scan.Columns s Cell) := Binary.batch (allFields s) (columns g)

def wire (gs : List (Scan.Columns s Cell)) : KBytes :=
  Binary.Writer.wire (allFields s) (gs.map columns)

inductive Failure where
  | source (reason : Snapshot.Error V2Bytes.Error)
  | closed
  | writer (reason : Stream.Writer.Error)
  deriving DecidableEq, Repr

/-- The writer runs only at source EOS. An error after complete groups
returns the original error without publishing a schema or record prefix. -/
def convert (l : V2Bytes.Limits) (ipc : Stream.Limits) (s : Schema)
    (bytes : Bytes) : Except Failure KBytes :=
  match readAll l s bytes with
  | .error e => .error (.source e)
  | .ok ⟨got, t⟩ =>
    match t.termination with
    | .closed => .error .closed
    | .readError e | .closeError e => .error (.source e)
    | .eos => (Stream.Writer.emit ipc (schema got) (t.batches.map batch)).mapError .writer

/-- Sum of reconstructed present byte lengths, including copied prefixes. -/
def payload (g : Scan.Columns s Cell) (i : Fin s.width) : Nat :=
  ((Binary.Writer.Column.windows (g.values i)).map List.length).sum

open Arrow.RecursiveSchema.Batch.Writer (padded)

/-- Validity, n+1 signed offsets and opaque octets, each aligned separately. -/
def bodySize (g : Scan.Columns s Cell) : Nat :=
  let n := g.rowCount
  (List.ofFn fun i => padded ((n + 7) / 8) + (padded (4 * (n + 1)) + padded (payload g i))).sum

/-- One node and three buffers per Binary field. -/
def recordSize (s : Schema) : Nat := 104 + 64 * s.width

def schemaSize (s : Schema) : Nat := Binary.Writer.schemaSize (allFields s)

structure RecordBounds (ipc : Stream.Limits) (g : Scan.Columns s Cell) : Prop where
  rows : g.rowCount ≤ ipc.schema.ipc.rows
  signedRows : g.rowCount < 2^63
  slots : s.width * g.rowCount ≤ ipc.slots
  offsets : ∀ i, payload g i < 2^31
  metadata : recordSize s ≤ ipc.schema.ipc.metadataBytes
  signedMetadata : recordSize s < 2^31
  body : bodySize g ≤ ipc.schema.ipc.bodyBytes
  signedBody : bodySize g < 2^63

/-- With no groups only the schema and batch limits apply. -/
structure Bounds (ipc : Stream.Limits) (gs : List (Scan.Columns s Cell)) : Prop where
  batches : gs.length ≤ ipc.schema.ipc.batches
  fields : s.width ≤ ipc.schema.ipc.fields
  depth : 0 < s.width → 0 < ipc.schema.depth
  metadata : schemaSize s ≤ ipc.schema.ipc.metadataBytes
  signedMetadata : schemaSize s < 2^31
  records : ∀ g ∈ gs, RecordBounds ipc g

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Ipc
