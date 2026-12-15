module

public import Silmaril.Formats.Parquet.FlatScan.Snappy.V2.Defs

/-! PyArrow 26.0.1, nullable physical INT32, dictionary disabled, Snappy,
V2, batch size eight and page size one. Both pages are unchanged. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.FlatScan.Snappy.V2.Examples

def header (compressed : Bool) : List UInt8 :=
  let n := if compressed then 16 else 8
  [21, 6, 21, if compressed then 60 else 28, 21, if compressed then 22 else 28, 92,
   21, n, 21, 2, 21, n, 21, 0, 21, 4, 21, 0, if compressed then 17 else 18, 28, 0, 0, 0]

def packed : List UInt8 := [28, 12, 5, 0, 0, 0, 94, 4, 0]
def raw : List UInt8 := [24, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0]

def source (tail : List UInt8) : Bytes := .ofList <|
  [80, 65, 82, 49] ++ header true ++ [3, 253] ++ packed ++ header false ++ [3, 11] ++ raw ++ tail

def column : Footer.ColumnChunk :=
  ⟨0, ⟨.int32, [3, 0], ["x"], 1, 12, 92, 73, 4, none, none, none, none⟩, none, none, none, none⟩

def slots : List (Option Int32) :=
  [some 5, none, some 5, some 5, some 5, some 5, some 5, some 5, some 24, some 9, none, some 0]

def limits : FlatScan.Limits := { page := ⟨24, 2, {}⟩, maxRows := 12, maxPageBytes := 30 }
def pages : ScalarPage.Limits := ⟨14, 30, ⟨8, 2⟩, 0⟩

end Silmaril.Formats.Parquet.FlatScan.Snappy.V2.Examples
