module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Float.ExampleBytes

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Float.Layout.Examples

open V2Float.Examples

/-- Synthetic corruption of RowGroup field 6 in group two. At byte 205
the signed Compact code 68 (34 bytes) becomes 66 (33 bytes). -/
def shortSource : Bytes := .ofList ((source false).toList.set 205 66)

def shortGroup : Footer.RowGroup := { rg true with totalCompressedSize := some 33 }

def shortMetadata : Footer.Metadata := { metadata with rowGroups := [rg false, shortGroup] }

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Float.Layout.Examples
