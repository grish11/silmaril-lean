module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Defs
public import Silmaril.Formats.Parquet.FlatScan.Snappy.V2.ExampleBytes

/-! The two original nullable PyArrow pages with a strict Compact footer.
The root has no repetition field. The leaf and metadata retain the writer's
encoding list and absolute first-data offset. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Examples

def fields : List FlatScan.Field := [⟨"x", .optional⟩]

def chunk : Footer.ColumnChunk := FlatScan.Snappy.V2.Examples.column
def group : Footer.RowGroup := ⟨[chunk], 92, 12, none, some 73⟩
def metadata : Footer.Metadata := ⟨2, schemaElements "s" fields, 12, [group], none⟩

def columnBytes : List UInt8 :=
  [21, 2, 25, 37, 6, 0, 25, 24, 1, 120, 21, 2, 22, 24, 22, 184, 1, 22, 146, 1, 38, 8, 0]

def groupBytes : List UInt8 :=
  [25, 28, 38, 0, 28] ++ columnBytes ++ [0, 22, 184, 1, 22, 24, 54, 146, 1, 0]

def footer : List UInt8 :=
  [21, 4, 25, 44, 72, 1, 115, 21, 2, 0, 21, 2, 37, 2, 24, 1, 120, 0, 22, 24, 25, 28] ++
    groupBytes ++ [0]

def tail : List UInt8 := footer ++ [61, 0, 0, 0, 80, 65, 82, 49]
def source : Bytes := FlatScan.Snappy.V2.Examples.source tail
def rows : Rows fields := FlatScan.Snappy.V2.Examples.slots.map (fun x _ => x)

def limits : Limits :=
  { maxGroups := 1, maxFileRows := 12, maxFileCells := 12, maxFileBytes := 146,
    plain := { groups := FlatScan.Snappy.V2.Examples.limits, pages := FlatScan.Snappy.V2.Examples.pages } }

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Examples
