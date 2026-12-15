module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Defs
public import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Writer.Defs

/-! Opt-in transport of complete flat INT64 source events to the checked
recursive V5 writer. The source must reach EOS before any IPC is returned. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc

open Silmaril.Relational
open Arrow.RecursiveSchema hiding Schema Limits Error

def field (f : String × FlatColumn.Layout) : Arrow.RecursiveSchema.Field Binary.Kind :=
  .node f.1 (f.2 == .optional) (.wire .int64) []

def schema (s : V2Int64.Schema) : Binary.Schema :=
  ⟨List.ofFn fun i => field (s.kind i)⟩

def row {s : V2Int64.Schema} (r : Scan.Row s Cell) : Binary.Rows.Row :=
  List.ofFn fun i => (r i).map Binary.Rows.Value.int64

def batch {s : V2Int64.Schema} (g : Scan.Columns s Cell) : Binary.Rows.Observation :=
  ⟨g.rowCount, g.toRows.map row⟩

inductive Failure where
  | source (reason : Snapshot.Error V2Int64.Error)
  | closed
  | writer (reason : Binary.Stream.Writer.Error)
  deriving DecidableEq, Repr

def convert (l : V2Int64.Limits) (ipc : Binary.Stream.Limits) (s : V2Int64.Schema)
    (bytes : Bytes) : Except Failure KBytes :=
  match readAll l s bytes with
  | .error e => .error (.source e)
  | .ok ⟨got, t⟩ =>
    match t.termination with
    | .closed => .error .closed
    | .readError e | .closeError e => .error (.source e)
    | .eos => (Binary.Stream.Writer.emit ipc (schema got) (t.batches.map batch)).mapError .writer

/-- Padded metadata size, with one childless field fragment per ordinal. -/
def schemaSize (s : V2Int64.Schema) : Nat :=
  Arrow.RecursiveSchema.Writer.Wire.schemaPrefixSize s.width +
    (List.ofFn fun i => Arrow.RecursiveSchema.Writer.Wire.fieldPrefixSize (s.kind i).1 0).sum

def header (s : V2Int64.Schema) : KBytes :=
  Arrow.StreamWriter.envelopeBytes (schemaSize s) ++
    Arrow.RecursiveSchema.Writer.Wire.metadataWith id (schema s)

/-- These bounds concern only the schema. Each record has its own budgets. -/
structure SchemaBounds (ipc : Binary.Stream.Limits) (s : V2Int64.Schema) : Prop where
  fields : s.width ≤ ipc.schema.ipc.fields
  depth : 0 < s.width → 0 < ipc.schema.depth
  metadata : schemaSize s ≤ ipc.schema.ipc.metadataBytes
  signedMetadata : schemaSize s < 2^31

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc
