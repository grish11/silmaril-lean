module

public import Silmaril.Formats.Parquet.DeltaPage.V2Bytes.Defs

/-! Unchanged chunk [4, 70) of a PyArrow 26.0.1 optional binary file.
The footer bytes are arbitrary in the page theorem. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.DeltaPage.V2Bytes.Examples

def header : List UInt8 :=
  [21, 6, 21, 84, 21, 84, 92, 21, 10, 21, 2, 21, 10, 21, 14, 21, 4, 21, 0, 18, 28, 0, 0, 0]

/-- The first prefix's zigzag code at absolute offset 34 is originally zero. -/
def raw (first : UInt8) : List UInt8 :=
  [128, 1, 4, 4, first, 1, 2, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0,
   128, 1, 4, 4, 4, 1, 2, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 255, 97, 98, 128]

def source (tail : List UInt8) (first : UInt8) : Bytes :=
  .ofList ([80, 65, 82, 49] ++ header ++ [3, 29] ++ raw first ++ tail)

def frame : Page.Frame :=
  ⟨⟨42, 42, none, .dataV2 ⟨5, 1, 5, 7, 2, 0, false⟩⟩, ⟨4, 28⟩, ⟨28, 70⟩⟩

def slots : List (Option Bytes) :=
  [some (.ofList [255, 97]), none, some (.ofList [255, 98]), some .empty, some (.ofList [128])]

def framing : Page.Limits := ⟨24, 1, {}⟩

def limits : DeltaPage.Limits :=
  let prefixes : DeltaBinaryPacked.Limits := ⟨40, 4, 128, 4, 1⟩
  let suffixes : DeltaLengthByteArray.Limits := ⟨{ prefixes with bytes := 22 }, 4, 2⟩
  ⟨⟨42, 42, ⟨5, 2⟩, 0⟩, prefixes, suffixes, ⟨prefixes, suffixes, 2, 5⟩⟩

def columnLimits : FlatColumn.Limits := ⟨framing, 66, 42, 5⟩

def metadata : Footer.ColumnMetadata :=
  ⟨.byteArray, [3, 7], ["b"], 0, 5, 66, 66, 4, none, none, none, none⟩

end Silmaril.Formats.Parquet.DeltaPage.V2Bytes.Examples
