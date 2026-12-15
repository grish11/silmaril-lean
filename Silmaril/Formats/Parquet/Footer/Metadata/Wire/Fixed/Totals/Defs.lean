module

public import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Fixed.ExampleBytes

@[expose] public section

namespace Silmaril.Formats.Parquet.Footer.Wire.Fixed.Totals

open Fixed.Examples

/-- Synthetic control. Shorten one total of the second group by one byte. Its required
expanded total is at byte 197 and its optional stored total at 203.
The Compact signed integer code changes from 64 to 62. -/
def shortSource (stored : Bool) : Bytes :=
  .ofList ((source false).toList.set (if stored then 203 else 197) 62)

/-- Only the later group is affected. Neither column nor row count changes. -/
def reportedGroup (stored later : Bool) : Footer.RowGroup :=
  { rg later with
    totalByteSize := if later && !stored then 31 else 32
    totalCompressedSize := some (if later && stored then 31 else 32) }

def shortMetadata (stored : Bool) : Footer.Metadata :=
  { metadata with rowGroups := [rg false, reportedGroup stored true] }

end Silmaril.Formats.Parquet.Footer.Wire.Fixed.Totals
