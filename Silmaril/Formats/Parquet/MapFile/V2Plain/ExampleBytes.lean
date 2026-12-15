module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.Wire
public import Silmaril.Formats.Parquet.MapPage.V2Plain.Examples

/-! Complete, unchanged 348-byte PyArrow 26.0.1 file when swap is false. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.MapFile.V2Plain.Examples

def names : Names := ⟨"schema", "m", true⟩

def column (name : String) (offset size : Int) : Footer.ColumnChunk :=
  ⟨0, ⟨.int32, [3, 0], ["m", "key_value", name], 0, 7, size, size, offset, none, none, none, none⟩,
    none, none, none, none⟩

def binding : Binding := ⟨column "key" 4 49, column "value" 53 37, ⟨4, 53⟩, ⟨53, 90⟩⟩
def rg : Footer.RowGroup := ⟨[binding.key, binding.value], 86, 5, some 4, some 86⟩
def metadata : Footer.Metadata :=
  ⟨2, names.schema, 5, [rg], some "parquet-cpp-arrow version 26.0.1"⟩

def footer : List UInt8 :=
  [21, 4, 25, 92, 53, 0, 24, 6, 115, 99, 104, 101, 109, 97, 21, 2, 0, 53, 2, 24,
   1, 109, 21, 2, 21, 2, 76, 44, 0, 0, 0, 53, 4, 24, 9, 107, 101, 121, 95, 118,
   97, 108, 117, 101, 21, 4, 0, 21, 2, 37, 0, 24, 3, 107, 101, 121, 0, 21, 2, 37,
   2, 24, 5, 118, 97, 108, 117, 101, 0, 22, 10, 25, 28, 25, 44, 38, 0, 28, 21, 2,
   25, 37, 6, 0, 25, 56, 1, 109, 9, 107, 101, 121, 95, 118, 97, 108, 117, 101, 3, 107,
   101, 121, 21, 0, 22, 14, 22, 98, 22, 98, 38, 8, 73, 28, 21, 0, 21, 0, 21, 2,
   0, 60, 41, 38, 10, 4, 25, 54, 2, 2, 10, 0, 0, 0, 38, 0, 28, 21, 2, 25,
   37, 6, 0, 25, 56, 1, 109, 9, 107, 101, 121, 95, 118, 97, 108, 117, 101, 5, 118, 97,
   108, 117, 101, 21, 0, 22, 14, 22, 74, 22, 74, 38, 106, 73, 28, 21, 0, 21, 0, 21,
   2, 0, 60, 41, 38, 10, 4, 25, 70, 2, 2, 6, 4, 0, 0, 0, 22, 172, 1, 22,
   10, 38, 8, 22, 172, 1, 0, 40, 32, 112, 97, 114, 113, 117, 101, 116, 45, 99, 112, 112,
   45, 97, 114, 114, 111, 119, 32, 118, 101, 114, 115, 105, 111, 110, 32, 50, 54, 46, 48, 46,
   49, 25, 44, 28, 0, 0, 28, 0, 0, 0]

def tailBytes := footer ++ [250, 0, 0, 0, 80, 65, 82, 49]
def bytes (swap : Bool) := MapPage.V2Plain.Examples.source swap tailBytes
def limits : Limits :=
  ⟨⟨348, {footer.maxFooterBytes := 250, maxSchemaDepth := 4}, ⟨24, 1, {}⟩, ⟨25, 5, ⟨7, 3⟩⟩⟩, 1, 5, 14⟩

end Silmaril.Formats.Parquet.MapFile.V2Plain.Examples
