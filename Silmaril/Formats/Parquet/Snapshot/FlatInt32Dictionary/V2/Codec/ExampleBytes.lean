module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.Defs
public import Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy.ExampleBytes

/-! Two original PyArrow chunks with a hand-assembled strict footer.
The optional x leaf changes codec and dictionary mode between groups. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.Examples

def fields : List FlatScan.Field := [⟨"x", .optional⟩]

def compressed : Footer.ColumnChunk :=
  ⟨0, DictionaryChunk.V2.Snappy.Examples.column false, none, none, none, none⟩

def plain : Footer.ColumnChunk :=
  ⟨0, ⟨.int32, [0, 3], ["x"], 0, 4, 38, 38, 95, none, none, none, none⟩, none, none, none, none⟩

def first : Footer.RowGroup := ⟨[compressed], 89, 8, none, some 91⟩
def second : Footer.RowGroup := ⟨[plain], 38, 4, none, none⟩

def metadata : Footer.Metadata := ⟨2, schemaElements "s" fields, 12, [first, second], none⟩

def firstColumn : List UInt8 :=
  [21, 2, 25, 53, 0, 6, 16, 25, 24, 1, 120, 21, 2, 22, 16, 22, 178, 1, 22, 182, 1, 38, 56, 38, 8, 0]

def secondColumn : List UInt8 :=
  [21, 2, 25, 37, 0, 6, 25, 24, 1, 120, 21, 0, 22, 8, 22, 76, 22, 76, 38, 190, 1, 0]

def firstBytes : List UInt8 := [25, 28, 38, 0, 28] ++ firstColumn ++ [0, 22, 178, 1, 22, 16, 54, 182, 1, 0]
def secondBytes : List UInt8 := [25, 28, 38, 0, 28] ++ secondColumn ++ [0, 22, 76, 22, 8, 0]

def footer : List UInt8 :=
  [21, 4, 25, 44, 72, 1, 115, 21, 2, 0, 21, 2, 37, 2, 24, 1, 120, 0, 22, 24, 25, 44] ++
    firstBytes ++ secondBytes ++ [0]

def tail : List UInt8 :=
  DictionaryChunk.V2.Fallback.Examples.plainHeader ++ [3, 11, 24, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0] ++
    footer ++ [97, 0, 0, 0, 80, 65, 82, 49]

def source : Bytes := DictionaryChunk.V2.Snappy.Examples.source false tail

def parts : List (Rows fields) :=
  [DictionaryChunk.V2.Fallback.Examples.slots.map (fun x _ => x),
   [fun _ => some 24, fun _ => some 9, fun _ => none, fun _ => some 0]]

def limits : Limits :=
  { maxGroups := 2, maxFileRows := 12, maxFileCells := 12, maxFileBytes := 238,
    dictionary := DictionaryChunk.V2.Snappy.Examples.limits }

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.Examples
