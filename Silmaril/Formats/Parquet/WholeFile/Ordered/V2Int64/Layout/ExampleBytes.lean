module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Layout.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.ExampleBytes

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Layout.Examples

/-- Replace the zigzag payload of RowGroup field 6 at absolute byte 106.
The page chain, column declarations, expanded group total and trailer stay intact. -/
def groupBytes := V2Int64.Examples.groupBytes.set 32 94
def footer := V2Int64.Examples.footer.set 54 94
def tail := V2Int64.Examples.tail.set 54 94
def source := DeltaPage.V2Packed.Examples.source tail 1 0
def rg := { V2Int64.Examples.rg with totalCompressedSize := some 47 }
def metadata := { V2Int64.Examples.metadata with rowGroups := [rg] }

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Layout.Examples
