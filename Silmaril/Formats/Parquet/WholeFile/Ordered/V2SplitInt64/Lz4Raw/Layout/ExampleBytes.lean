module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.ExampleBytes

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Layout.Examples

open V2SplitInt64.Lz4Raw.Examples

/-- Synthetic control with one total of the second group reduced by one byte. Its required
expanded total is at byte 213 and its optional stored total at 219.
The Compact signed integer code changes from 84 to 82. -/
def shortSource (compressed : Bool) : Bytes :=
  .ofList ((source false).toList.set (if compressed then 219 else 213) 82)

/-- Only the later group is affected. Neither column nor row count changes. -/
def reportedGroup (compressed later : Bool) : Footer.RowGroup :=
  { rg later with
    totalByteSize := if later && !compressed then 41 else (rg later).totalByteSize
    totalCompressedSize := some (if later && compressed then 41 else (stored later : Int)) }

def shortMetadata (compressed : Bool) : Footer.Metadata :=
  { metadata with rowGroups := [rg false, reportedGroup compressed true] }

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Layout.Examples
