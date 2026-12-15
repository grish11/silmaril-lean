module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Layout.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Ipc.Defs

/-! Opt-in transport of complete codec-7 physical INT64 groups to signed V5 IPC. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Ipc

export V2SplitInt64.Ipc (Output Bounds cuts wireSize)
export V2Int64.Ipc (schema schemaSize batch row)
export V2Int64.Ipc.Record (wire)

/-- Callers must explicitly select whether to check original file layout. -/
inductive Mode where
  | valuesOnly
  | requireLayout
  deriving DecidableEq, Repr

def Mode.layoutOK (mode : Mode) (l : Lz4Raw.Limits) (s : Schema) (bytes : Bytes) : Bool :=
  match mode with
  | .valuesOnly => true
  | .requireLayout => Layout.check l s bytes

inductive Failure where
  | source (cause : Snapshot.Error Lz4Raw.Error)
  | closed
  | layout
  | target (cause : V2SplitInt64.Ipc.Failure)
  deriving DecidableEq, Repr

/-- Source EOS precedes the selected layout gate, then target preflight.
Values-only mode makes no layout claim. Errors carry no output bytes. -/
def convert (mode : Mode) (l : Lz4Raw.Limits) (o : Output) (s : Schema) (bytes : Bytes) : Except Failure KBytes :=
  match Lz4Raw.readAll l s bytes with
  | .error e => .error (.source e)
  | .ok ⟨_, t⟩ =>
    match t.termination with
    | .closed => .error .closed
    | .readError e | .closeError e => .error (.source e)
    | .eos =>
      if mode.layoutOK l s bytes then (V2SplitInt64.Ipc.emit o t.batches).mapError .target
      else .error .layout

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Ipc
