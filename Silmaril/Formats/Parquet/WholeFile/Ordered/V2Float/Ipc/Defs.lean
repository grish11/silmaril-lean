module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Float.Defs
public import Silmaril.Formats.Arrow.MetadataWriter.Float32Schema.Defs

/-! Opt-in conversion of complete ordered FLOAT groups to V5 SINGLE records.
All observations use raw IEEE binary32 words. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Float.Ipc

open Silmaril.Relational Arrow.MetadataWriter
open Float32Schema (Declaration Slot Words)

structure Output where
  arrow : Arrow.ObservationLimits
  maxBytes : Nat

inductive Failure where
  | source (cause : Snapshot.Error V2Float.Error)
  | closed
  | ipc (cause : Arrow.Error)
  | size (limit actual : Nat)
  | mismatch
  deriving DecidableEq, Repr

def field (s : Schema) (i : Fin s.width) : Declaration :=
  ⟨(s.kind i).1, (s.kind i).2 == .optional⟩

def fields (s : Schema) := List.ofFn (field s)

variable {s : Schema}

def columns (g : Scan.Columns s Cell) : List Words :=
  List.ofFn fun i => ⟨field s i, g.values i⟩

def row (r : Scan.Row s Cell) : List Slot := List.ofFn r

structure Batch where
  count : Nat
  rows : List (List Slot)
  deriving DecidableEq, Repr

def batch (g : Scan.Columns s Cell) : Batch := ⟨g.rowCount, g.toRows.map row⟩

def cuts (gs : List (Scan.Columns s Cell)) := gs.map (·.rowCount)

def frame (g : Scan.Columns s Cell) := Float32Schema.frame g.rowCount (columns g)

def records (gs : List (Scan.Columns s Cell)) :=
  (gs.map frame).foldr (· ++ ·) Arrow.StreamWriter.eos

def wire (gs : List (Scan.Columns s Cell)) := Float32Schema.header (fields s) ++ records gs

def recordSize (width n : Nat) := 8 + (104 + 48 * width) + width * Float32Schema.extent n

/-- Full serialized length, including the schema envelope and terminal marker. -/
def wireSize (s : Schema) (counts : List Nat) :=
  8 + Float32Schema.schemaSize (fields s) + (counts.map (recordSize s.width)).sum + 8

/-- Cumulative budgets apply to all batches, including every empty cut.
The byte limit bounds stream length. It does not bound peak allocation. -/
def preflight (o : Output) (s : Schema) (counts : List Nat) : Except Failure Unit := do
  if counts.length > o.arrow.ipc.batches then throw (.ipc (.limit .batches))
  (Arrow.Body.checkBudget o.arrow s.width counts.sum).mapError .ipc
  let size := wireSize s counts
  if size > o.maxBytes then throw (.size o.maxBytes size)

def decode {input : KBytes} (o : Output) (b : Float32Schema.Binding o.arrow.ipc input)
    (f : Arrow.BatchFrame (b.fields.map Float32Schema.carrier)) : Except Arrow.Error Batch := do
  let rows ← Float32Schema.decode o.arrow b f
  return ⟨f.metadata.rowCount, rows⟩

/-- Bind SINGLE before selecting the physical carrier. The native loop
requires the final EOS to exhaust the input. Sum all rows before decoding. -/
def read (o : Output) (input : KBytes) : Except Failure (List Declaration × List Batch) := do
  if input.len > o.maxBytes then throw (.size o.maxBytes input.len)
  let b ← (Float32Schema.bindSchema o.arrow.ipc input).mapError .ipc
  let fs ← (Arrow.Stream.readBatches o.arrow.ipc input (b.fields.map Float32Schema.carrier)
    o.arrow.ipc.batches b.next []).mapError .ipc
  (Arrow.Body.checkBudget o.arrow b.fields.length (fs.map (·.metadata.rowCount)).sum).mapError .ipc
  let groups ← (fs.mapM (decode o b)).mapError .ipc
  return (b.fields, groups)

def emit (o : Output) (gs : List (Scan.Columns s Cell)) : Except Failure KBytes := do
  preflight o s (cuts gs)
  let head ← (Float32Schema.emitSchema o.arrow.ipc (fields s)).mapError .ipc
  let b ← (Float32Schema.bindSchema o.arrow.ipc head).mapError .ipc
  let rs ← (gs.mapM fun g => Float32Schema.emitRecord o.arrow b g.rowCount (columns g)).mapError .ipc
  let bytes := head ++ rs.foldr (· ++ ·) Arrow.StreamWriter.eos
  if (← read o bytes) = (fields s, gs.map batch) then return bytes
  else throw .mismatch

/-- No schema or record bytes are returned on a source error, including
an error after any number of complete groups. -/
def convert (l : Limits) (o : Output) (s : Schema) (bytes : Bytes) : Except Failure KBytes :=
  match readAll l s bytes with
  | .error e => .error (.source e)
  | .ok ⟨_, t⟩ =>
    match t.termination with
    | .closed => .error .closed
    | .readError e | .closeError e => .error (.source e)
    | .eos => emit o t.batches

/-- Only count-dependent per-message gates. Aggregate rows and cells
supply the corresponding bounds for every individual group. -/
structure PerRecord (o : Output) (width n : Nat) : Prop where
  rows : n ≤ o.arrow.ipc.rows
  signedRows : n < 2^63
  metadata : 104 + 48 * width ≤ o.arrow.ipc.metadataBytes
  signedMetadata : 104 + 48 * width < 2^31
  body : width * Float32Schema.extent n ≤ o.arrow.ipc.bodyBytes
  signedBody : width * Float32Schema.extent n < 2^63

structure Bounds (o : Output) (s : Schema) (counts : List Nat) : Prop where
  schema : Float32Schema.SchemaBounds o.arrow.ipc (fields s)
  batches : counts.length ≤ o.arrow.ipc.batches
  rows : counts.sum ≤ o.arrow.totalRows
  cells : s.width * counts.sum ≤ o.arrow.totalCells
  bytes : wireSize s counts ≤ o.maxBytes
  records : ∀ n ∈ counts, PerRecord o s.width n

def Required (g : Scan.Columns s Cell) : Prop :=
  ∀ i, (s.kind i).2 = .required → ∀ x ∈ g.values i, x.isSome

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Float.Ipc
