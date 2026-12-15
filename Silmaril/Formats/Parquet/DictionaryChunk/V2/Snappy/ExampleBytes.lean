module

public import Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy.Defs
public import Silmaril.Formats.Parquet.DictionaryChunk.V2.Fallback.ExampleBytes

/-! PyArrow 26.0.1 emitted a compressed dictionary and two raw V2
suffixes. A second vector wraps just the IDs in a raw Snappy literal. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy.Examples

def dictionaryHeader : List UInt8 :=
  [21, 4, 21, 16, 21, 20, 76, 21, 4, 21, 0, 18, 0, 0]

def indexedHeader (compressed : Bool) : List UInt8 :=
  if compressed then
    [21, 6, 21, 10, 21, 14, 92, 21, 8, 21, 2, 21, 8, 21, 16, 21, 4, 21, 0, 17, 28, 0, 0, 0]
  else V2.Examples.dataHeader

def ids (compressed : Bool) : List UInt8 :=
  if compressed then [3, 8, 1, 3, 2] else [1, 3, 2]

def source (compressed : Bool) (tail : List UInt8) : Bytes := .ofList <|
  [80, 65, 82, 49] ++ dictionaryHeader ++ [8, 28, 7, 0, 0, 0, 252, 255, 255, 255] ++
  indexedHeader compressed ++ [3, 13] ++ ids compressed ++ Fallback.Examples.plainHeader ++
  [3, 11, 248, 255, 255, 255, 9, 0, 0, 0, 0, 0, 0, 0] ++ tail

def stop (compressed : Bool) : Nat := if compressed then 97 else 95

def column (compressed : Bool) : Footer.ColumnMetadata :=
  { Fallback.Examples.column with codec := 1, dataPageOffset := 28, totalCompressedSize := stop compressed - 4 }

def limits : Limits := { Fallback.Examples.limits with maxDictionaryBytes := 10 }

end Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy.Examples
