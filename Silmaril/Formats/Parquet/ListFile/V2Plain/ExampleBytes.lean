module

public import Silmaril.Formats.Parquet.ListFile.V2Plain.Wire
public import Silmaril.Formats.Parquet.ListPage.V2Plain.Examples

/-! Complete, unchanged 225-byte PyArrow 26.0.1 file. The page example
supplies the first 45 bytes, including the opening magic. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.ListFile.V2Plain.Examples

def names : Names := ⟨"schema", "xs", true⟩

def chunk : Footer.ColumnChunk :=
  ⟨0, ⟨.int32, [3, 0], ["xs", "list", "element"], 0, 7, 41, 41, 4, none, none, none, none⟩,
    none, none, none, none⟩

def rg : Footer.RowGroup := ⟨[chunk], 41, 5, some 4, some 41⟩
def metadata : Footer.Metadata :=
  ⟨2, names.schema, 5, [rg], some "parquet-cpp-arrow version 26.0.1"⟩

def footer : List UInt8 :=
  [21, 4, 25, 76, 53, 0, 24, 6, 115, 99, 104, 101, 109, 97, 21, 2, 0, 53, 2, 24,
   2, 120, 115, 21, 2, 21, 6, 76, 60, 0, 0, 0, 53, 4, 24, 4, 108, 105, 115, 116,
   21, 2, 0, 21, 2, 37, 2, 24, 7, 101, 108, 101, 109, 101, 110, 116, 0, 22, 10, 25,
   28, 25, 28, 38, 0, 28, 21, 2, 25, 37, 6, 0, 25, 56, 2, 120, 115, 4, 108, 105,
   115, 116, 7, 101, 108, 101, 109, 101, 110, 116, 21, 0, 22, 14, 22, 82, 22, 82, 38, 8,
   73, 28, 21, 0, 21, 0, 21, 2, 0, 60, 41, 38, 10, 4, 25, 70, 2, 2, 4, 6,
   0, 0, 0, 22, 82, 22, 10, 38, 8, 22, 82, 0, 40, 32, 112, 97, 114, 113, 117, 101,
   116, 45, 99, 112, 112, 45, 97, 114, 114, 111, 119, 32, 118, 101, 114, 115, 105, 111, 110, 32,
   50, 54, 46, 48, 46, 49, 25, 28, 28, 0, 0, 0]

def tailBytes := footer ++ [172, 0, 0, 0, 80, 65, 82, 49]
def bytes := ListPage.V2Plain.Examples.source tailBytes
def limits : Limits :=
  ⟨⟨225, {footer.maxFooterBytes := 172, maxSchemaDepth := 4},
    ListPage.V2Plain.Examples.framing, ListPage.V2Plain.Examples.limits⟩, 1, 5, 7⟩

def page : ListPage.V2Plain.Result :=
  ⟨ListPage.V2Plain.Examples.frame, .absent, ListPage.V2Plain.Examples.rows.flatMap ListPage.rowEvents,
    ListPage.V2Plain.Examples.rows⟩

end Silmaril.Formats.Parquet.ListFile.V2Plain.Examples
