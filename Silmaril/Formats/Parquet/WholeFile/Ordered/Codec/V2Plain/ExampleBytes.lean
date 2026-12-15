module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Examples

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Examples

/-- Keep y and its footer record unchanged. For b, change the stored
page size from 6 to 8, the footer codec to 1 and the stored chunk
size from 27 to 29. The V2 flag remains absent. The two mask bytes
precede a raw block containing one literal and an overlapping copy. -/
def source : Bytes :=
  let original := Ordered.V2Plain.Examples.source.toList
  let front := (original.take 54).set 36 16
  let tail := ((original.drop 58).set 71 2).set 77 58
  .ofList (front ++ [4, 0, 0, 10, 1, 0] ++ tail)

def limits : Int32ByteArrayGroup.Limits :=
  { maxFileBytes := 156, snapshot := { maxSchemaDepth := 2 },
    column := { maxRows := 2, maxPageBytes := 8, maxChunkBytes := 29 }, maxValueBytes := 0 }

end Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Examples
