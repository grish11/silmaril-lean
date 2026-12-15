module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Ipc.Defs

/-! Opt-in transport of complete codec-1 physical INT64 groups to signed V5 IPC. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Ipc

export V2SplitInt64.Ipc (Output Bounds cuts wireSize)
export V2Int64.Ipc (schema schemaSize batch row)
export V2Int64.Ipc.Record (wire)

inductive Failure where
  | source (cause : Snapshot.Error Snappy.Error)
  | closed
  | target (cause : V2SplitInt64.Ipc.Failure)
  deriving DecidableEq, Repr

/-- Only source EOS passes the ordered groups to the shared bounded emitter.
The layout certificate is optional. An error carries no output bytes. -/
def convert (l : Snappy.Limits) (o : Output) (s : Schema) (bytes : Bytes) : Except Failure KBytes :=
  match Snappy.readAll l s bytes with
  | .error e => .error (.source e)
  | .ok ⟨_, t⟩ =>
    match t.termination with
    | .closed => .error .closed
    | .readError e | .closeError e => .error (.source e)
    | .eos => (V2SplitInt64.Ipc.emit o t.batches).mapError .target

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Ipc
