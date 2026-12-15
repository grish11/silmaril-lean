module

public import Silmaril.Formats.Parquet.DeltaPage.V2Packed.Defs

/-! Unchanged tag-5 chunk at [4, 52) of a PyArrow 26.0.1 nullable
INT64 file. The remaining file bytes are arbitrary to the page reader. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.DeltaPage.V2Packed.Examples

def header : List UInt8 :=
  [21, 6, 21, 48, 21, 48, 92, 21, 12, 21, 4, 21, 12, 21, 10, 21, 4, 21, 0, 18, 28, 0, 0, 0]

/-- The original active width is 1 and the unused widths are zero. -/
def raw (active unused : UInt8) : List UInt8 :=
  [128, 2, 4, 4, 255, 255, 255, 255, 31, 3, active, unused, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0]

def source (tail : List UInt8) (active unused : UInt8) : Bytes :=
  .ofList ([80, 65, 82, 49] ++ header ++ [3, 45] ++ raw active unused ++ tail)

def frame : Page.Frame :=
  ⟨⟨24, 24, none, .dataV2 ⟨6, 2, 6, 5, 2, 0, false⟩⟩, ⟨4, 28⟩, ⟨28, 52⟩⟩

def slots : List (Option Int64) :=
  [some (-4294967296), none, some (-4294967298), some (-4294967299), none, some (-4294967301)]

def framing : Page.Limits := ⟨24, 1, {}⟩

def limits : DeltaPage.Limits :=
  let packed : DeltaBinaryPacked.Limits := ⟨22, 4, 256, 4, 1⟩
  let inactive : DeltaLengthByteArray.Limits := ⟨packed, 0, 0⟩
  ⟨⟨24, 24, ⟨6, 2⟩, 0⟩, packed, inactive, ⟨packed, inactive, 0, 0⟩⟩

end Silmaril.Formats.Parquet.DeltaPage.V2Packed.Examples
