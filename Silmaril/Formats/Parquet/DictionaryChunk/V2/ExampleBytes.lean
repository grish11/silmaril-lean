module

public import Silmaril.Formats.Parquet.DictionaryChunk.V2.Defs

/-! The file prefix through offset 84 from PyArrow 26.0.1, with dictionary
encoding, no compression or statistics, V2 pages, page size 1 and write batch size 4.
Both data pages refer to the same two-entry dictionary. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.DictionaryChunk.V2.Examples

def dictionaryHeader : List UInt8 :=
  [0x15, 4, 0x15, 16, 0x15, 16, 0x4c, 0x15, 4, 0x15, 0, 0x12, 0, 0]

def dataHeader : List UInt8 :=
  [0x15, 6, 0x15, 10, 0x15, 10, 0x5c, 0x15, 8, 0x15, 2, 0x15, 8,
    0x15, 16, 0x15, 4, 0x15, 0, 0x12, 0x1c, 0, 0, 0]

def source (tail : List UInt8) : Bytes := .ofList <|
  [0x50, 0x41, 0x52, 0x31] ++ dictionaryHeader ++ [7, 0, 0, 0, 252, 255, 255, 255] ++
  dataHeader ++ [3, 13, 1, 3, 2] ++ dataHeader ++ [3, 11, 1, 3, 5] ++ tail

def column : Footer.ColumnMetadata :=
  ⟨.int32, [0, 3, 8], ["x"], 0, 8, 80, 80, 26, none, some 4, none, none⟩

def limits : Limits :=
  ⟨⟨24, 3, {}⟩, ⟨5, 5, ⟨4, 2⟩, 0⟩, ⟨3, 3⟩, 8, 2, 8⟩

def slots : List (Option Int32) :=
  [some 7, none, some (-4), some 7, some (-4), some 7, none, some (-4)]

end Silmaril.Formats.Parquet.DictionaryChunk.V2.Examples
