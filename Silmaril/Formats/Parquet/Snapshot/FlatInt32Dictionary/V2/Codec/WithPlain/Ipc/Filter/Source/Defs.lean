module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Projection.Source.Defs

/-! Checked IPC for a logical scan of the fully read four-branch INT32 source. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Filter

open Silmaril.Relational
open Projection (Selection fields observe)

/-- The full-row predicate of Arrow.Events.EventStream.scan. Only true keeps a row. -/
abbrev Predicate := (s : Scan.Schema String Unit) → Scan.Predicate s FlatInt32.Cell

/-- Read every original leaf before scanning. Each original group yields
one writer observation, even if no row survives or no field is requested. -/
def convert (l : Limits) (cap : DictionaryChunk.V2.Snappy.Scanner.Budget)
    (ipc : Arrow.RecursiveSchema.Binary.Stream.Limits) (s : Bytes) (select : Selection) (keep : Predicate) :
    Except Ipc.Error KBytes := do
  let (sn, fs) ← (Snappy.openFile l s).mapError .opening
  let parts ← ((List.range sn.groupCount).mapM (sn.readGroup (WithPlain.decodeGroup l cap fs))).mapError .source
  let q := select (ToIpc.schema fs)
  (Arrow.RecursiveSchema.Binary.Stream.Writer.emit ipc (Ipc.schema (fields fs q))
    (parts.map fun rs => observe (q.scan (keep (ToIpc.schema fs)) rs))).mapError .writer

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Filter
