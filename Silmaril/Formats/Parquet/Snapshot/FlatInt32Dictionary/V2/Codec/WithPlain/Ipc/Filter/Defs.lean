module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Filter.Source.Defs
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Projection.Defs

@[expose] public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Filter

open Silmaril.Relational

/-- Keep the original group positions and full typed rows for independent
packing by Projection.wire. False and unknown both discard the row. -/
def retained {fs : List FlatScan.Field} (keep : Predicate) (parts : List (Rows fs)) : List (Rows fs) :=
  parts.map (Scan.select (keep (ToIpc.schema fs)))

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Filter
