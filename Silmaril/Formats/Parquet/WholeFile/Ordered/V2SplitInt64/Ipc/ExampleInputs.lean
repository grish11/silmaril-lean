module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Ipc.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.ExampleBytes

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Ipc.Examples

open Silmaril.Relational

/-- Original 271-byte input. Each of its two records needs 152 metadata
bytes and 32 body bytes. The serialized stream needs 552 bytes. -/
def output : Output :=
  ⟨{schema.ipc := ⟨152, 32, 1, 3, 2⟩, schema.depth := 1, slots := 3}, 6, 6, 552⟩

/-- A synthetic zero-row writer input under the original schema. -/
def zero : Scan.Columns V2SplitInt64.Examples.schema Cell := ⟨0, fun _ => [], fun _ => rfl⟩

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Ipc.Examples
