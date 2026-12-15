module

public import Silmaril.Formats.Arrow.MetadataWriter.Float64Schema.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Double.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.Defs

/-! Opt-in V5 DOUBLE stream with exactly one record. Only the record
layout uses the signed carrier. No floating arithmetic or integer schema
serialization occurs. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Record

open Silmaril.Relational
open Arrow.MetadataWriter.Float64Schema (Declaration)

abbrev Budget := Arrow.RecursiveSchema.Binary.Stream.Limits
abbrev Slot := Option UInt64

def fields (s : Schema) : List Declaration :=
  List.ofFn fun i => ⟨(s.kind i).1, (s.kind i).2 == .optional⟩

/-- The physical layout is selected only after DOUBLE schema readback. -/
def carrier {l : Arrow.Limits} {input : KBytes} (b : Arrow.MetadataWriter.Float64Schema.Binding l input) :
    Arrow.RecursiveSchema.Binary.Schema :=
  ⟨b.fields.map fun f => .node f.name f.nullable (.wire .int64) []⟩

variable {s : Schema}

def signed (g : Scan.Columns s Cell) : Scan.Columns s V2Int64.Cell where
  rowCount := g.rowCount
  values i := (g.values i).map (Option.map UInt64.toInt64)
  length_eq i := by simp [g.length_eq i]

def Required (g : Scan.Columns s Cell) : Prop :=
  ∀ i, (s.kind i).2 = .required → ∀ x ∈ g.values i, x.isSome

def pieces (xs : List Slot) : List KBytes :=
  [Arrow.Writer.emitBitmap xs, Arrow.Writer.emitWords 8 (xs.map fun x => (x.getD 0).toNat)]

def observe (g : Scan.Columns s Cell) : List (List Slot) := g.toRows.map List.ofFn

inductive Failure where
  | ipc (reason : Arrow.Error)
  | write (reason : Arrow.RecursiveSchema.Batch.Writer.Error)
  | frame (reason : Arrow.RecursiveSchema.Batch.Error)
  | rows (reason : Arrow.RecursiveSchema.Binary.Rows.Error)
  | kind
  | terminal
  | mismatch
  deriving DecidableEq, Repr

def recover : Arrow.RecursiveSchema.Binary.Rows.Cell → Except Failure Slot
  | none => .ok none
  | some (.int64 w) => .ok (some w.toUInt64)
  | _ => .error .kind

structure Observation where
  schema : List Declaration
  rowCount : Nat
  rows : List (List Slot)
  eos : Nat
  deriving DecidableEq, Repr

/-- Read one native record and require modern EOS to exhaust the input. -/
def read (l : Budget) (input : KBytes) : Except Failure Observation := do
  let b ← (Arrow.MetadataWriter.Float64Schema.bindSchema l.schema.ipc input).mapError .ipc
  if l.schema.ipc.batches = 0 then throw (.ipc (.limit .batches))
  let f ← (Arrow.RecursiveSchema.Batch.readFrame l (carrier b) input b.next).mapError .frame
  let obs ← (Arrow.RecursiveSchema.Binary.Stream.observer.decode f).mapError .rows
  let rows ← obs.rows.mapM (List.mapM recover)
  let .eos ← (Arrow.readEnvelope l.schema.ipc input f.next).mapError .ipc | throw .terminal
  if f.next + 8 ≠ input.len then throw .terminal
  return ⟨b.fields, obs.rowCount, rows, f.next⟩

def frame (g : Scan.Columns s Cell) : KBytes := V2Int64.Ipc.Record.frame (signed g)

def wire (g : Scan.Columns s Cell) : KBytes :=
  Arrow.MetadataWriter.Float64Schema.header (fields s) ++ (frame g ++ Arrow.StreamWriter.eos)

def expected (g : Scan.Columns s Cell) (offset : Nat) : Observation :=
  ⟨fields s, g.rowCount, observe g, offset⟩

/-- Emit no bytes unless the bound native reader recovers the entire record. -/
def emit (l : Budget) (g : Scan.Columns s Cell) : Except Failure KBytes := do
  if l.schema.ipc.batches = 0 then throw (.ipc (.limit .batches))
  let head ← (Arrow.MetadataWriter.Float64Schema.emitSchema l.schema.ipc (fields s)).mapError .ipc
  let b ← (Arrow.MetadataWriter.Float64Schema.bindSchema l.schema.ipc head).mapError .ipc
  let data ← (Arrow.RecursiveSchema.Binary.Stream.Writer.serializeBatch l (carrier b)
    (V2Int64.Ipc.batch (signed g))).mapError .write
  let bytes := head ++ (data ++ Arrow.StreamWriter.eos)
  if (← read l bytes) = expected g (bytes.len - 8) then return bytes
  else throw .mismatch

structure Bounds (l : Budget) (s : Schema) (rows : Nat) : Prop where
  schema : Arrow.MetadataWriter.Float64Schema.SchemaBounds l.schema.ipc (fields s)
  record : V2Int64.Ipc.Record.RecordBounds l s.width rows
  batches : 0 < l.schema.ipc.batches

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Record
