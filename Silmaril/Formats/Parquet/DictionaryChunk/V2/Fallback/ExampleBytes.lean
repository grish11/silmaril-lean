module

public import Silmaril.Formats.Parquet.DictionaryChunk.V2.Fallback.Defs
public import Silmaril.Formats.Parquet.DictionaryChunk.V2.ExampleBytes

/-! PyArrow 26.0.1 with the dictionary-only example's options and a
dictionary page size limit of eight bytes. The first 55 bytes coincide. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.DictionaryChunk.V2.Fallback.Examples

def plainHeader : List UInt8 :=
  [0x15, 6, 0x15, 28, 0x15, 28, 0x5c, 0x15, 8, 0x15, 2, 0x15, 8,
    0x15, 0, 0x15, 4, 0x15, 0, 0x12, 0x1c, 0, 0, 0]

/-- Offset 52 is the ID width. The original writer emits 1. -/
def source (tail : List UInt8) (width : UInt8 := 1) : Bytes := .ofList <|
  (V2.Examples.source []).toList.take 52 ++ [width, 3, 2] ++ plainHeader ++
    [3, 11, 248, 255, 255, 255, 9, 0, 0, 0, 0, 0, 0, 0] ++ tail

def column : Footer.ColumnMetadata :=
  { V2.Examples.column with totalCompressedSize := 89, totalUncompressedSize := 89 }

def limits : Limits :=
  { V2.Examples.limits with scalar := ⟨14, 14, ⟨4, 2⟩, 0⟩ }

def slots : List (Option Int32) :=
  [some 7, none, some (-4), some 7, some (-8), some 9, none, some 0]

end Silmaril.Formats.Parquet.DictionaryChunk.V2.Fallback.Examples
