module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.ExampleBytes

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Layout.Examples

open V2SplitInt32.Examples

/-- Shorten one total of the second group by one byte. Its required
expanded total is at byte 199 and its optional stored total at 205.
The Compact signed integer code changes from 68 to 66. -/
def shortSource (stored : Bool) : Bytes :=
  .ofList ((source false).toList.set (if stored then 205 else 199) 66)

/-- Only the later group is affected. Neither column nor row count changes. -/
def reportedGroup (stored later : Bool) : Footer.RowGroup :=
  { rg later with
    totalByteSize := if later && !stored then 33 else 34
    totalCompressedSize := some (if later && stored then 33 else 34) }

def shortMetadata (stored : Bool) : Footer.Metadata :=
  { metadata with rowGroups := [rg false, reportedGroup stored true] }

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Layout.Examples
