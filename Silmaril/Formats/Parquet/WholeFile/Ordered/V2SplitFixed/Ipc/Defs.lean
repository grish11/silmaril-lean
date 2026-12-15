module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Defs
public import Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Stream.Defs

/-! An opt-in physical conversion from ordered fixed-byte Parquet groups
to uncompressed little-endian FixedSizeBinary IPC. No logical type conversion. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Ipc

open Silmaril.Relational
open Arrow.MetadataWriter.FixedSizeBinarySchema (Declaration schemaSize)
open Arrow.Writer.FixedSizeBinary

def field (s : Schema) (i : Fin s.width) : Declaration :=
  ⟨(s.kind i).1, (s.kind i).2.layout == .optional, (s.kind i).2.width⟩

def fields (s : Schema) := List.ofFn (field s)

def batch {s : Schema} (g : Scan.Columns s Cell) : Stream.Batch :=
  ⟨g.rowCount, List.ofFn fun i => ⟨field s i, g.values i⟩⟩

/-- Arrow reserves a full physical slot for every row, even if a whole
Parquet leaf has no present cells. Each field contributes its own width. -/
def bodyBytes (s : Schema) (n : Nat) :=
  ((fields s).map fun f => bodySize f.width n).sum

def recordBytes (s : Schema) (n : Nat) := 8 + Record.metadataSize s.width + bodyBytes s n

def streamBytes (s : Schema) (cuts : List Nat) :=
  Stream.schemaEnd (fields s) + (cuts.map (recordBytes s)).sum + 8

/-- Target limits on names, field count, leaf widths and footer cuts.
Cell validity and width admission are derived from source evidence. -/
structure Bounds (o : Stream.Limits) (s : Schema) (cuts : List Nat) : Prop where
  count : s.width ≤ o.arrow.ipc.fields
  signedMetadata : schemaSize (fields s) < 2^31
  metadata : schemaSize (fields s) ≤ o.arrow.ipc.metadataBytes
  records : ∀ n ∈ cuts, Record.Bounds o.arrow.ipc n s.width (bodyBytes s n)
  aggregate : Stream.Aggregate o s.width cuts (streamBytes s cuts)

def cuts {l : Limits} {r : Root} (f : File l r) :=
  f.metadata.rowGroups.map (·.numRows.toNat)

inductive Failure where
  | source (reason : Snapshot.Error V2SplitFixed.Error)
  | closed
  | target (reason : Stream.Failure)
  deriving DecidableEq, Repr

/-- Enter the existing checked writer only after complete source EOS.
No bytes are returned for a failed open, failed group or early close. -/
def convert (l : Limits) (o : Stream.Limits) (s : Schema) (bytes : Bytes) : Except Failure KBytes :=
  match readAll l s bytes with
  | .error e => .error (.source e)
  | .ok ⟨schema, t⟩ =>
    match t.termination with
    | .closed => .error .closed
    | .readError e | .closeError e => .error (.source e)
    | .eos => (Stream.emit o (fields schema) (t.batches.map batch)).mapError .target

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Ipc
