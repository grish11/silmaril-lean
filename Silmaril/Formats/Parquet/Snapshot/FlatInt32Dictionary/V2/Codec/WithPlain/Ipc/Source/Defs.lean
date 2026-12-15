module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Source.Defs
public import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Writer.Defs

/-! Opt-in V5 IPC emission for the four-branch INT32 source. Keep the
physical leaf descriptors alongside the typed snapshot rows. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc

open Silmaril.Relational

inductive Error where
  | opening (reason : Snapshot.Error Snappy.Error)
  | source (reason : Snapshot.Error WithPlain.Error)
  | writer (reason : Arrow.RecursiveSchema.Binary.Stream.Writer.Error)
  deriving DecidableEq, Repr

/-- The logical row type alone does not retain requiredness. -/
def schema (fs : List FlatScan.Field) : Arrow.RecursiveSchema.Binary.Schema :=
  ⟨fs.map fun f => .node f.name (f.layout == .optional) (.wire .int32) []⟩

def row (fs : List FlatScan.Field) (r : Scan.Row (ToIpc.schema fs) FlatInt32.Cell) :
    Arrow.RecursiveSchema.Binary.Rows.Row :=
  List.ofFn fun i : Fin fs.length => (r i).map .int32

def batch (fs : List FlatScan.Field) (rs : Reader.RowGroup (ToIpc.schema fs) FlatInt32.Cell) :
    Arrow.RecursiveSchema.Binary.Rows.Observation :=
  ⟨rs.length, rs.map (row fs)⟩

/-- Open once. Materialize every indexed group before calling the checked
writer. A source error returns no stream, including for a readable prefix. -/
def convert (l : Limits) (cap : DictionaryChunk.V2.Snappy.Scanner.Budget)
    (ipc : Arrow.RecursiveSchema.Binary.Stream.Limits) (s : Bytes) : Except Error KBytes := do
  let (sn, fs) ← (Snappy.openFile l s).mapError .opening
  let parts ← ((List.range sn.groupCount).mapM (sn.readGroup (WithPlain.decodeGroup l cap fs))).mapError .source
  (Arrow.RecursiveSchema.Binary.Stream.Writer.emit ipc (schema fs) (parts.map (batch fs))).mapError .writer

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc
