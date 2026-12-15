module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer.Defs
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Defs

/-! Complete tag-9 INT32 events to a checked Arrow V5 signed Int32 stream.
All schema, record and reader operations are the existing signed ones. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Ipc

open Silmaril.Relational
export Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc (recordMetadataBytes bodyBytes)

/-- Retain every ordinal, name and requiredness in the mixed writer's input type. -/
def physical (s : Schema) : Scan.Schema String WholeFile.Kind :=
  ⟨s.width, fun i => ((s.kind i).1, .int32 (s.kind i).2)⟩

def identity (s : Schema) := Scan.Projection.id (physical s)

/-- Change only the schema index. Signed values and null slots are unchanged. -/
def liftGroup {s : Schema} (g : Scan.Columns s Cell) : Scan.Columns (physical s) WholeFile.Value :=
  ⟨g.rowCount, g.values, g.length_eq⟩

def schema (s : Schema) := V2Plain.Binary.schema (identity s)

def row {s : Schema} (r : Scan.Row s Cell) := V2Plain.Binary.row (identity s) r

def batch {s : Schema} (g : Scan.Columns s Cell) := V2Plain.Binary.batch (identity s) (liftGroup g)

def RequiredSlots {s : Schema} (g : Scan.Columns s Cell) : Prop :=
  V2Plain.Binary.RequiredSlots (identity s) (liftGroup g)

def schemaSize (s : Schema) := V2Plain.Binary.Writer.schemaSize (identity s)

def wire (s : Schema) (gs : List (Scan.Columns s Cell)) : KBytes :=
  V2Plain.Binary.Writer.wire (identity s) (gs.map liftGroup)

structure Output where
  arrow : Arrow.RecursiveSchema.Binary.Stream.Limits
  totalRows : Nat
  totalCells : Nat
  maxBytes : Nat

def Output.observation (o : Output) : Arrow.ObservationLimits :=
  ⟨o.arrow.schema.ipc, o.totalRows, o.totalCells⟩

inductive Failure where
  | source (cause : Snapshot.Error V2SplitInt32.Error)
  | closed
  | ipc (cause : Arrow.Error)
  | size (limit actual : Nat)
  | writer (cause : Arrow.RecursiveSchema.Binary.Stream.Writer.Error)
  deriving DecidableEq, Repr

variable {s : Schema}

def cuts (gs : List (Scan.Columns s Cell)) := gs.map (·.rowCount)

/-- Schema and record envelopes, padded metadata and bodies, and the eight-byte EOS. -/
def wireSize (s : Schema) (counts : List Nat) : Nat :=
  8 + schemaSize s +
    (counts.map fun n => 8 + recordMetadataBytes s.width + bodyBytes s.width n).sum + 8

/-- Check cumulative counts and predicted serialized length before invoking the writer. -/
def preflight (o : Output) (s : Schema) (counts : List Nat) : Except Failure Unit := do
  if counts.length > o.arrow.schema.ipc.batches then throw (.ipc (.limit .batches))
  (Arrow.Body.checkBudget o.observation s.width counts.sum).mapError .ipc
  let size := wireSize s counts
  if size > o.maxBytes then throw (.size o.maxBytes size)

/-- The checked writer validates its own native readback. Cap the returned
bytes even for inputs outside the independent profile. -/
def emit (o : Output) (gs : List (Scan.Columns s Cell)) : Except Failure KBytes := do
  preflight o s (cuts gs)
  let bytes ← (Arrow.RecursiveSchema.Binary.Stream.Writer.emit o.arrow (schema s) (gs.map batch)).mapError .writer
  if bytes.len > o.maxBytes then throw (.size o.maxBytes bytes.len)
  return bytes

/-- A read error discards the complete source prefix before any IPC is emitted. -/
def convert (l : Limits) (o : Output) (s : Schema) (bytes : Bytes) : Except Failure KBytes :=
  match readAll l s bytes with
  | .error e => .error (.source e)
  | .ok ⟨_, t⟩ =>
    match t.termination with
    | .closed => .error .closed
    | .readError e | .closeError e => .error (.source e)
    | .eos => emit o t.batches

/-- One field node and two buffers per field. Each slot, even null,
occupies four bytes in the values buffer. Both buffers are padded. -/
structure RecordBounds (ipc : Arrow.RecursiveSchema.Binary.Stream.Limits) (width n : Nat) : Prop where
  rows : n ≤ ipc.schema.ipc.rows
  signedRows : n < 2^63
  slots : width * n ≤ ipc.slots
  metadata : recordMetadataBytes width ≤ ipc.schema.ipc.metadataBytes
  signedMetadata : recordMetadataBytes width < 2^31
  body : bodyBytes width n ≤ ipc.schema.ipc.bodyBytes
  signedBody : bodyBytes width n < 2^63

/-- Numeric conditions on original group sizes. The cumulative byte cap
concerns serialized output. Schema and per-record limits are independent. -/
structure Bounds (o : Output) (s : Schema) (counts : List Nat) : Prop where
  fields : s.width ≤ o.arrow.schema.ipc.fields
  depth : s.width > 0 → o.arrow.schema.depth > 0
  metadata : schemaSize s ≤ o.arrow.schema.ipc.metadataBytes
  signedMetadata : schemaSize s < 2^31
  batches : counts.length ≤ o.arrow.schema.ipc.batches
  rows : counts.sum ≤ o.totalRows
  cells : s.width * counts.sum ≤ o.totalCells
  bytes : wireSize s counts ≤ o.maxBytes
  records : ∀ n ∈ counts, RecordBounds o.arrow s.width n

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Ipc
