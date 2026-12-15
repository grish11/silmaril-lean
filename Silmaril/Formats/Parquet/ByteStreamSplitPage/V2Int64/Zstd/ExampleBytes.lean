module

public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Snappy.ExampleBytes
public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Zstd.Defs

/-! PyArrow 26.0.1 compressed INT64 pages have field 7 set to true.
Omission and false below are synthetic. False also sets equal body sizes. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Zstd.Examples

open V2Int64.Examples (rows definitions nulls)

export V2Int64.Snappy.Examples (words expanded detailEnd start)

def codec : FlatColumn.Zstd.CompressionLimits := ⟨32, 1⟩

/-- Standard single-segment frame, one compressed block and no trailer. -/
def packed : List UInt8 :=
  [40, 181, 47, 253, 32, 32, 117, 0, 0, 64, 0, 255, 0, 0, 128, 127, 0, 0, 1, 0, 131, 142, 8]

def stored (opt : Bool) := (definitions opt .original).length + packed.length

def output (opt : Bool) (flag : Option Bool) :=
  (definitions opt .original).length + (if flag.getD true then expanded.length else packed.length)

def header (opt : Bool) (flag : Option Bool) : List UInt8 :=
  let n := if opt then 10 else 8
  [21, 6, 21, UInt8.ofNat (2 * output opt flag), 21, UInt8.ofNat (2 * stored opt), 92, 21, n,
   21, UInt8.ofNat (2 * nulls opt .original), 21, n, 21, 18, 21,
   UInt8.ofNat (2 * (definitions opt .original).length), 21, 0] ++
    detailEnd flag ++ [0]

def source (tail : List UInt8) (opt : Bool) (flag : Option Bool) : Bytes :=
  .ofList ([80, 65, 82, 49] ++ header opt flag ++ definitions opt .original ++ packed ++ tail)

def span (opt : Bool) (flag : Option Bool) : Footer.Span := ⟨4, start flag + stored opt⟩

def frame (opt : Bool) (flag : Option Bool) : Page.Frame :=
  ⟨⟨output opt flag, stored opt, none,
    .dataV2 ⟨rows opt, nulls opt .original, rows opt, 9, (definitions opt .original).length, 0, flag.getD true⟩⟩,
    ⟨4, start flag⟩, ⟨start flag, start flag + stored opt⟩⟩

def limits (opt : Bool) (flag : Option Bool) : ByteStreamSplitPage.Limits :=
  ⟨⟨stored opt, output opt flag, ⟨rows opt, (definitions opt .original).length⟩, 0⟩, ⟨4, 32, 8⟩⟩

end Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Zstd.Examples
