module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.Defs

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.Examples

open Silmaril.Relational

def fields : Schema := ⟨2, fun i => if i.val = 0 then ("n", .optional) else ("r", .required)⟩
def emptyGroup : Scan.Columns fields Cell := ⟨0, fun _ => [], fun _ => rfl⟩
def extremes : Scan.Columns fields Cell :=
  ⟨2, fun i => if i.val = 0 then [none, some Int64.minValue] else [some Int64.minValue, some Int64.maxValue],
    by intro i; split <;> rfl⟩

def caps : Arrow.RecursiveSchema.Binary.Stream.Limits :=
  { slots := 4
    schema := { depth := 1, ipc := { fields := 2, rows := 2, batches := 2, bodyBytes := 48, metadataBytes := 240 } } }

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.Examples
