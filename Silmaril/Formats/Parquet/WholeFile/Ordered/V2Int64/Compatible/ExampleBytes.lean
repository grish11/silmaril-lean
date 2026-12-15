module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.ExampleBytes

/-! Unmodified PyArrow 26.0.1 output for the six-slot nullable INT64
column. The original Compact footer occupies [52, 174). -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible.Examples

def creator := "parquet-cpp-arrow version 26.0.1"

def root : Footer.SchemaElement := ⟨none, none, some .required, "schema", some 1⟩
def rg := { V2Int64.Examples.rg with fileOffset := some 4 }
def metadata : Footer.Metadata :=
  ⟨2, [root, leaf ("n", .optional)], 6, [rg], some creator⟩

def columnBytes : List UInt8 :=
  [21, 4, 25, 37, 6, 10, 25, 24, 1, 110, 21, 0, 22, 12, 22, 96, 22, 96, 38, 8,
   73, 28, 21, 0, 21, 10, 21, 2, 0, 60, 41, 6, 25, 38, 4, 8, 0, 0]

def groupBytes : List UInt8 :=
  [25, 28, 38, 0, 28] ++ columnBytes ++ [0, 22, 96, 22, 12, 38, 8, 22, 96, 0]

def creatorBytes : List UInt8 :=
  [112, 97, 114, 113, 117, 101, 116, 45, 99, 112, 112, 45, 97, 114, 114, 111, 119,
   32, 118, 101, 114, 115, 105, 111, 110, 32, 50, 54, 46, 48, 46, 49]

def footer : List UInt8 :=
  [21, 4, 25, 44, 53, 0, 24, 6, 115, 99, 104, 101, 109, 97, 21, 2, 0,
   21, 4, 37, 2, 24, 1, 110, 0, 22, 12, 25, 28] ++ groupBytes ++
    [40, 32] ++ creatorBytes ++ [25, 28, 28, 0, 0, 0]

def tail : List UInt8 := footer ++ [122, 0, 0, 0, 80, 65, 82, 49]
def source := DeltaPage.V2Packed.Examples.source tail 1 0

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible.Examples
