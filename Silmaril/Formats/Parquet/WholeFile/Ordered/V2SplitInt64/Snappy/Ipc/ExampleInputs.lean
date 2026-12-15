module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Ipc.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.ExampleBytes

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Ipc.Examples

/-- Exact target caps for the unchanged 269-byte file. The schema and
both records have 152 bytes of metadata. The bodies occupy 48 and 32 bytes. -/
def output : Output :=
  ⟨{schema.ipc := ⟨152, 48, 1, 5, 2⟩, schema.depth := 1, slots := 5}, 8, 8, 568⟩

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Ipc.Examples
