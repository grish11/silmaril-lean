module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.ExampleBytes

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Layout.Examples

open V2Bytes.Examples

/-- Synthetic corruption of RowGroup field 6 in group two. At byte 239
the signed Compact code 98 (49 bytes) becomes 96 (48 bytes). -/
def shortSource : Bytes := .ofList ((source 0).toList.set 239 96)

def shortGroup : Footer.RowGroup := { rg true with totalCompressedSize := some 48 }

def shortMetadata : Footer.Metadata := { metadata with rowGroups := [rg false, shortGroup] }

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Layout.Examples
