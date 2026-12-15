module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.Defs

/-! Complete tag-9 INT64 events to a checked Arrow V5 signed Int64 stream.
All schema, record and reader operations are the existing signed ones. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Ipc

open Silmaril.Relational
export V2Int64.Ipc (schema row batch schemaSize SchemaBounds)
export V2Int64.Ipc.Record (RequiredSlots RecordBounds wire)

structure Output where
  arrow : Arrow.RecursiveSchema.Binary.Stream.Limits
  totalRows : Nat
  totalCells : Nat
  maxBytes : Nat

def Output.observation (o : Output) : Arrow.ObservationLimits :=
  ⟨o.arrow.schema.ipc, o.totalRows, o.totalCells⟩

inductive Failure where
  | source (cause : Snapshot.Error V2SplitInt64.Error)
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
    (counts.map fun n => 8 + V2Int64.Ipc.Record.metadataSize s.width + s.width * V2Int64.Ipc.Record.extent n).sum + 8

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

/-- Numeric conditions on original group sizes. The cumulative byte cap
concerns serialized output. Schema and per-record limits are independent. -/
structure Bounds (o : Output) (s : Schema) (counts : List Nat) : Prop where
  schema : SchemaBounds o.arrow s
  batches : counts.length ≤ o.arrow.schema.ipc.batches
  rows : counts.sum ≤ o.totalRows
  cells : s.width * counts.sum ≤ o.totalCells
  bytes : wireSize s counts ≤ o.maxBytes
  records : ∀ n ∈ counts, RecordBounds o.arrow s.width n

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Ipc
