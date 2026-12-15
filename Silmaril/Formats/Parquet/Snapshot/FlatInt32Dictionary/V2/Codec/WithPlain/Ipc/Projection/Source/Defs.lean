module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Source.Defs

/-! Logical projection of the fully read four-branch INT32 source. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Projection

open Silmaril.Relational

/-- The same schema-dependent, checked positions as Arrow.Events.EventStream.scan. -/
abbrev Selection := (s : Scan.Schema String Unit) → Scan.Projection s

/-- Copy the physical descriptor at each requested position. The logical
schema alone does not distinguish optional from required. -/
def fields (fs : List FlatScan.Field) (q : Scan.Projection (ToIpc.schema fs)) : List FlatScan.Field :=
  List.ofFn fun j => fs[(q.index j).val]

def cells {s : Scan.Schema String Unit} (r : Scan.Row s FlatInt32.Cell) : Arrow.RecursiveSchema.Binary.Rows.Row :=
  List.ofFn fun i => (r i).map .int32

def observe {s : Scan.Schema String Unit} (rs : Scan.Table s FlatInt32.Cell) :
    Arrow.RecursiveSchema.Binary.Rows.Observation :=
  ⟨rs.length, rs.map cells⟩

/-- Open once and read every original leaf of every group before projection.
A failed group returns the original indexed error, even at output width zero. -/
def convert (l : Limits) (cap : DictionaryChunk.V2.Snappy.Scanner.Budget)
    (ipc : Arrow.RecursiveSchema.Binary.Stream.Limits) (s : Bytes) (select : Selection) :
    Except Ipc.Error KBytes := do
  let (sn, fs) ← (Snappy.openFile l s).mapError .opening
  let parts ← ((List.range sn.groupCount).mapM (sn.readGroup (WithPlain.decodeGroup l cap fs))).mapError .source
  let q := select (ToIpc.schema fs)
  (Arrow.RecursiveSchema.Binary.Stream.Writer.emit ipc (Ipc.schema (fields fs q))
    (parts.map fun rs => observe (q.project rs))).mapError .writer

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Projection
