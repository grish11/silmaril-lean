module

public import Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Record.Defs
public import Silmaril.Formats.Arrow.StreamWriter.Window.Defs

/-! Opt-in finite little-endian uncompressed V5 FixedSizeBinary streams.
One schema, adjacent records and exactly one modern terminal EOS. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Stream

open MetadataWriter.FixedSizeBinarySchema (Declaration SchemaBounds header schemaSize)
open StreamWriter (Window eos)

structure Limits where
  arrow : ObservationLimits
  maxBytes : Nat

inductive Failure where
  | bytes
  | ipc (reason : Arrow.Error)
  deriving DecidableEq, Repr

structure Batch where
  rows : Nat
  columns : List Record.Column
  deriving DecidableEq

def Batch.size (b : Batch) : Nat :=
  8 + Record.metadataSize b.columns.length + Record.bodyExtent b.rows b.columns

def Batch.frame (b : Batch) : KBytes := Record.canonical b.rows b.columns

def Batch.Admitted (l : Arrow.Limits) (fs : List Declaration) (b : Batch) : Prop :=
  b.columns.map Record.Column.field = fs ∧ (∀ c ∈ b.columns, c.Shape b.rows) ∧
    Record.Bounds l b.rows b.columns.length (Record.bodyExtent b.rows b.columns)

def schemaEnd (fs : List Declaration) := 8 + schemaSize fs

def byteCount (fs : List Declaration) (xs : List Batch) :=
  schemaEnd fs + (xs.map Batch.size).sum + 8

/-- Aggregate limits include empty batches and all field positions, even nulls. -/
structure Aggregate (l : Limits) (width : Nat) (cuts : List Nat) (size : Nat) : Prop where
  batches : cuts.length ≤ l.arrow.ipc.batches
  rows : cuts.sum ≤ l.arrow.totalRows
  cells : width * cuts.sum ≤ l.arrow.totalCells
  bytes : size ≤ l.maxBytes

structure Admitted (l : Limits) (fs : List Declaration) (xs : List Batch) : Prop where
  schema : SchemaBounds l.arrow.ipc fs
  records : ∀ b ∈ xs, b.Admitted l.arrow.ipc fs
  totals : Aggregate l fs.length (xs.map Batch.rows) (byteCount fs xs)

def records (xs : List Batch) : KBytes := (xs.map Batch.frame).foldr (· ++ ·) eos

def wire (fs : List Declaration) (xs : List Batch) := header fs ++ records xs

/-- Check aggregate limits before constructing frames. Each checked writer
also applies its own schema or record limits. -/
def emit (l : Limits) (fs : List Declaration) (xs : List Batch) : Except Failure KBytes :=
  if byteCount fs xs > l.maxBytes then .error .bytes
  else Except.mapError Failure.ipc do
    if xs.length > l.arrow.ipc.batches then throw (.limit .batches)
    Body.checkBudget l.arrow fs.length (xs.map Batch.rows).sum
    let head ← MetadataWriter.FixedSizeBinarySchema.emitSchema l.arrow.ipc fs
    let parts ← xs.mapM fun b => Record.emitRecord l.arrow.ipc fs b.rows b.columns
    return head ++ parts.foldr (· ++ ·) eos

structure Trace where
  fields : List Declaration
  schemaEnd : Nat
  records : List Record.Result
  eosOffset : Nat
  deriving DecidableEq

def Trace.batches (t : Trace) : List Batch := t.records.map fun b => ⟨b.rows, b.columns⟩

/-- Inspect the envelope even at zero batch fuel. Apply the cumulative
row and cell check after reading each record, before retaining it. -/
def drain (l : ObservationLimits) (input : KBytes) (fs : List Declaration) :
    Nat → Nat → Nat → List Record.Result → Except Error (List Record.Result × Nat)
  | remaining, pos, used, acc => do
    match ← readEnvelope l.ipc input pos with
    | .eos =>
      if pos + 8 = input.len then return (acc.reverse, pos)
      else throw (.malformed .trailingBytes)
    | .metadata _ =>
      match remaining with
      | 0 => throw (.limit .batches)
      | fuel + 1 =>
        let b ← Record.readRecord l.ipc fs input pos
        Body.checkBudget l fs.length (used + b.rows)
        drain l input fs fuel b.next (used + b.rows) (b :: acc)

/-- Fail the entire read on the first error. The input cap includes framing. -/
def read (l : Limits) (input : KBytes) : Except Failure Trace :=
  if input.len > l.maxBytes then .error .bytes
  else Except.mapError Failure.ipc do
    let (fs, start) ← MetadataWriter.FixedSizeBinarySchema.readSchema l.arrow.ipc input
    let (rs, stop) ← drain l.arrow input fs l.arrow.ipc.batches start 0 []
    return ⟨fs, start, rs, stop⟩

/-- Original adjacent record windows with the shared metadata spelling.
Each body independently binds the positional descriptors, widths and masks. -/
inductive Chain (l : Arrow.Limits) (input : KBytes) (fs : List Declaration) :
    Nat → List Record.Result → Nat → Prop
  | nil (pos) : Chain l input fs pos [] pos
  | cons {pos stop n cs ds body rs}
      (fields : cs.map Record.Column.field = fs) (wf : body.wf = true)
      (cells : Record.BodyWire body.toList n 0 cs ds) (caps : Record.Bounds l n cs.length body.len)
      (window : Window (Record.frame n cs ds body) input pos)
      (more : Chain l input fs (pos + (Record.frame n cs ds body).len) rs stop) :
      Chain l input fs pos (⟨n, cs, pos + (Record.frame n cs ds body).len⟩ :: rs) stop

/-- Prefix evidence ends at a record boundary. The terminal check is separate. -/
structure Prefix (l : Limits) (input : KBytes) (t : Trace) : Prop where
  valid : input.wf = true
  schema : SchemaBounds l.arrow.ipc t.fields
  head : Window (header t.fields) input 0
  start : t.schemaEnd = schemaEnd t.fields
  chain : Chain l.arrow.ipc input t.fields t.schemaEnd t.records t.eosOffset
  totals : Aggregate l t.fields.length (t.records.map Record.Result.rows) input.len

def positions : Nat → List Batch → List Record.Result
  | _, [] => []
  | pos, b :: xs => ⟨b.rows, b.columns, pos + b.size⟩ :: positions (pos + b.size) xs

def expected (fs : List Declaration) (xs : List Batch) : Trace :=
  ⟨fs, schemaEnd fs, positions (schemaEnd fs) xs, schemaEnd fs + (xs.map Batch.size).sum⟩

end Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Stream
