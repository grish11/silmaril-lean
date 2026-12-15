module

public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.ExampleBytes

/-! PyArrow 26.0.1 compressed INT64 pages have field 7 set to true.
Omission and false below are synthetic. False also sets equal body sizes. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Lz4Raw.Examples

open V2Int64.Examples (rows definitions nulls)

def words (opt : Bool) : List (Option Int64) :=
  [some (-9223372036854775808)] ++ (if opt then [none] else []) ++ [some 9223372036854775807, some 0, some 0]

def packed : List UInt8 := [79, 0, 255, 0, 0, 4, 0, 4, 80, 0, 128, 127, 0, 0]

def expanded : List UInt8 := (List.replicate 7 [0, 255, 0, 0]).flatten ++ [128, 127, 0, 0]

def stored (opt : Bool) := (definitions opt .original).length + packed.length

def output (opt : Bool) (flag : Option Bool) :=
  (definitions opt .original).length + (if flag.getD true then expanded.length else packed.length)

/-- Compact delta to field 8 changes when field 7 is omitted. -/
def detailEnd : Option Bool → List UInt8
  | none => [44, 0, 0]
  | some b => [if b then 17 else 18, 28, 0, 0]

def header (opt : Bool) (flag : Option Bool) : List UInt8 :=
  let n := if opt then 10 else 8
  [21, 6, 21, UInt8.ofNat (2 * output opt flag), 21, UInt8.ofNat (2 * stored opt), 92, 21, n,
   21, UInt8.ofNat (2 * nulls opt .original), 21, n, 21, 18, 21,
   UInt8.ofNat (2 * (definitions opt .original).length), 21, 0] ++
    detailEnd flag ++ [0]

/-- Synthetic offset 5 exceeds the four literal bytes of history. -/
def badOffset : List UInt8 := packed.set 5 5

def source (tail : List UInt8) (opt : Bool) (flag : Option Bool) (suffix : List UInt8 := packed) : Bytes :=
  .ofList ([80, 65, 82, 49] ++ header opt flag ++ definitions opt .original ++ suffix ++ tail)

def start (flag : Option Bool) := if flag.isSome then 28 else 27

def span (opt : Bool) (flag : Option Bool) : Footer.Span := ⟨4, start flag + stored opt⟩

def frame (opt : Bool) (flag : Option Bool) : Page.Frame :=
  ⟨⟨output opt flag, stored opt, none,
    .dataV2 ⟨rows opt, nulls opt .original, rows opt, 9, (definitions opt .original).length, 0, flag.getD true⟩⟩,
    ⟨4, start flag⟩, ⟨start flag, start flag + stored opt⟩⟩

def limits (opt : Bool) (flag : Option Bool) : ByteStreamSplitPage.Limits :=
  ⟨⟨stored opt, output opt flag, ⟨rows opt, (definitions opt .original).length⟩, 0⟩, ⟨4, 32, 8⟩⟩

end Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Lz4Raw.Examples
