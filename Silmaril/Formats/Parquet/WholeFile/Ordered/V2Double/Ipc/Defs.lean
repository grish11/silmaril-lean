module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Record.Defs

/-! Opt-in conversion of complete ordered binary64 groups to one V5
DOUBLE stream. Records use the checked signed carrier from Record. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc

open Silmaril.Relational
open Arrow.MetadataWriter.Float64Schema (Declaration Binding)
open Record (fields)

structure Output where
  arrow : Record.Budget
  totalRows : Nat
  totalCells : Nat
  maxBytes : Nat

def Output.observation (o : Output) : Arrow.ObservationLimits :=
  ⟨o.arrow.schema.ipc, o.totalRows, o.totalCells⟩

inductive Failure where
  | source (cause : Snapshot.Error V2Double.Error)
  | closed
  | ipc (cause : Arrow.Error)
  | write (ordinal : Nat) (cause : Arrow.RecursiveSchema.Batch.Writer.Error)
  | read (ordinal offset : Nat) (cause : Arrow.RecursiveSchema.Binary.Stream.Cause)
  | recover (cause : Record.Failure)
  | size (limit actual : Nat)
  | mismatch
  deriving DecidableEq, Repr

structure Batch where
  count : Nat
  rows : List (List Record.Slot)
  deriving DecidableEq, Repr

variable {s : Schema}

def batch (g : Scan.Columns s Cell) : Batch := ⟨g.rowCount, Record.observe g⟩
def cuts (gs : List (Scan.Columns s Cell)) := gs.map (·.rowCount)
def physical (g : Scan.Columns s Cell) := V2Int64.Ipc.batch (Record.signed g)

def records (gs : List (Scan.Columns s Cell)) :=
  (gs.map Record.frame).foldr (· ++ ·) Arrow.StreamWriter.eos

def wire (gs : List (Scan.Columns s Cell)) :=
  Arrow.MetadataWriter.Float64Schema.header (fields s) ++ records gs

def recordSize (width n : Nat) :=
  8 + V2Int64.Ipc.Record.metadataSize width + width * V2Int64.Ipc.Record.extent n

def wireSize (s : Schema) (counts : List Nat) :=
  8 + Arrow.MetadataWriter.Float64Schema.schemaSize (fields s) + (counts.map (recordSize s.width)).sum + 8

/-- Count every record, including empty ones. The byte cap is on the
serialized output. It does not bound peak allocation. -/
def preflight (o : Output) (s : Schema) (counts : List Nat) : Except Failure Unit := do
  if counts.length > o.arrow.schema.ipc.batches then throw (.ipc (.limit .batches))
  (Arrow.Body.checkBudget o.observation s.width counts.sum).mapError .ipc
  let size := wireSize s counts
  if size > o.maxBytes then throw (.size o.maxBytes size)

def recover (obs : Arrow.RecursiveSchema.Binary.Rows.Observation) : Except Failure Batch := do
  let rows ← (obs.rows.mapM (List.mapM Record.recover)).mapError .recover
  return ⟨obs.rowCount, rows⟩

/-- DOUBLE binding precedes all use of the physical layout. The native
drain checks the terminal envelope even when batch fuel reaches zero. -/
def read (o : Output) (input : KBytes) : Except Failure (List Declaration × List Batch) := do
  if input.len > o.maxBytes then throw (.size o.maxBytes input.len)
  let b ← (Arrow.MetadataWriter.Float64Schema.bindSchema o.arrow.schema.ipc input).mapError .ipc
  have wf : input.wf = true := by
    have h := b.checked
    cases hw : input.wf <;> simp [Arrow.MetadataWriter.Float64Schema.readSchema, hw, bind, Except.bind, throw, throwThe] at h ⊢
  let (done, term) := Arrow.RecursiveSchema.Stream.drainWith Arrow.RecursiveSchema.Binary.Stream.observer
    o.arrow (Record.carrier b) input wf o.arrow.schema.ipc.batches 0 b.next []
  match term with
  | .failed j pos e => throw (.read j pos e)
  | .eos _ _ =>
    let groups := done.map (·.observed)
    (Arrow.Body.checkBudget o.observation b.fields.length (groups.map (·.rowCount)).sum).mapError .ipc
    let batches ← groups.mapM recover
    return (b.fields, batches)

/-- Serialize only records under matching DOUBLE declarations. The stream
writer below owns the cumulative check and full native comparison. -/
def serializeRecords {input : KBytes} (o : Output) (b : Binding o.arrow.schema.ipc input)
    (gs : List (Scan.Columns s Cell)) : Except Failure (List KBytes) := do
  if b.fields ≠ fields s then throw .mismatch
  (Arrow.RecursiveSchema.Stream.Writer.writeRecordsWith
    (Arrow.RecursiveSchema.Binary.Stream.Writer.serializeBatch o.arrow (Record.carrier b))
    0 (gs.map physical)).mapError fun (ordinal, cause) => .write ordinal cause

def emit (o : Output) (gs : List (Scan.Columns s Cell)) : Except Failure KBytes := do
  preflight o s (cuts gs)
  let head ← (Arrow.MetadataWriter.Float64Schema.emitSchema o.arrow.schema.ipc (fields s)).mapError .ipc
  let b ← (Arrow.MetadataWriter.Float64Schema.bindSchema o.arrow.schema.ipc head).mapError .ipc
  let rs ← serializeRecords o b gs
  let bytes := Arrow.RecursiveSchema.Stream.Writer.assemble head rs
  if (← read o bytes) = (fields s, gs.map batch) then return bytes
  else throw .mismatch

/-- A complete source prefix on error is never passed to the writer. -/
def convert (l : Limits) (o : Output) (s : Schema) (bytes : Bytes) : Except Failure KBytes :=
  match readAll l s bytes with
  | .error e => .error (.source e)
  | .ok ⟨_, t⟩ =>
    match t.termination with
    | .closed => .error .closed
    | .readError e | .closeError e => .error (.source e)
    | .eos => emit o t.batches

/-- The native record planner also has per-record row, slot, depth,
metadata and body limits, including signed wire ranges. -/
structure Bounds (o : Output) (s : Schema) (counts : List Nat) : Prop where
  schema : Arrow.MetadataWriter.Float64Schema.SchemaBounds o.arrow.schema.ipc (fields s)
  batches : counts.length ≤ o.arrow.schema.ipc.batches
  rows : counts.sum ≤ o.totalRows
  cells : s.width * counts.sum ≤ o.totalCells
  bytes : wireSize s counts ≤ o.maxBytes
  records : ∀ n ∈ counts, V2Int64.Ipc.Record.RecordBounds o.arrow s.width n

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc
