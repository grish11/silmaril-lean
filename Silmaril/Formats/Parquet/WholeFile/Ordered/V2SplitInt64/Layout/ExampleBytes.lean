module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.ExampleBytes

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Layout.Examples

open V2SplitInt64.Examples

/-- Shorten one total of the second group by one byte. Its required
expanded total is at byte 215 and its optional stored total at 221.
The Compact signed integer code changes from 84 to 82. -/
def shortSource (stored : Bool) : Bytes :=
  .ofList ((source false).toList.set (if stored then 221 else 215) 82)

/-- Only the later group is affected. Neither column nor row count changes. -/
def reportedGroup (stored later : Bool) : Footer.RowGroup :=
  { rg later with
    totalByteSize := if later && !stored then 41 else 42
    totalCompressedSize := some (if later && stored then 41 else 42) }

def shortMetadata (stored : Bool) : Footer.Metadata :=
  { metadata with rowGroups := [rg false, reportedGroup stored true] }

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Layout.Examples
