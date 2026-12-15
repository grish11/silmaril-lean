module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Defs

/-! A hand-assembled strict file with two required groups. PyArrow reads this
file, but its own writer uses a different root repetition convention. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Examples

def fields : List FlatScan.Field := [⟨"x", .required⟩]
def start (second : Bool) : Nat := if second then 45 else 4
def value (second : Bool) : Int32 := if second then 9 else 7

def chunk (second : Bool) : Footer.ColumnChunk :=
  ⟨0, ⟨.int32, [0, 3, 8], ["x"], 0, 1, 41, 41, start second + 17, none, some (start second),
    none, none⟩, none, none, none, none⟩

def group (second : Bool) : Footer.RowGroup := ⟨[chunk second], 41, 1, none, none⟩

def metadata : Footer.Metadata :=
  ⟨2, schemaElements "s" fields, 2, [group false, group true], none⟩

def dictionaryHeader : List UInt8 := [21, 4, 21, 8, 21, 8, 76, 21, 2, 21, 0, 0, 0]
def dataHeader : List UInt8 := [21, 6, 21, 6, 21, 6, 92, 21, 2, 21, 0, 21, 2, 21, 16, 21, 0, 21, 0, 0, 0]

def chunkBytes (entry : UInt8) : List UInt8 :=
  dictionaryHeader ++ [entry, 0, 0, 0] ++ dataHeader ++ [1, 2, 0]

def columnBytes (second : Bool) : List UInt8 :=
  [21, 2, 25, 53, 0, 6, 16, 25, 24, 1, 120, 21, 0, 22, 2, 22, 82, 22, 82,
    38, if second then 124 else 42, 38, if second then 90 else 8, 0]

def groupBytes (second : Bool) : List UInt8 :=
  [25, 28, 38, 0, 28] ++ columnBytes second ++ [0, 22, 82, 22, 2, 0]

def footer : List UInt8 :=
  [21, 4, 25, 44, 72, 1, 115, 21, 2, 0, 21, 2, 37, 0, 24, 1, 120, 0, 22, 4, 25, 44] ++
    groupBytes false ++ groupBytes true ++ [0]

def source : Bytes :=
  .ofList ([80, 65, 82, 49] ++ chunkBytes 7 ++ chunkBytes 9 ++ footer ++ [93, 0, 0, 0, 80, 65, 82, 49])

def part (second : Bool) : Rows fields := [fun _ => some (value second)]

def limits : Limits :=
  { maxGroups := 2, maxFileRows := 2, maxFileCells := 2, maxFileBytes := 187,
    dictionary := ⟨⟨21, 2, {}⟩, ⟨3, 3, ⟨1, 0⟩, 0⟩, ⟨1, 3⟩, 1, 1, 4⟩ }

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Examples
