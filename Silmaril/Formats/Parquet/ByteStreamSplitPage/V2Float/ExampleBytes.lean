module

public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Float.Defs

/-! The unpadded chunk occupies [4, 46) in an unchanged PyArrow 26.0.1
file. The padded derivative changes both header sizes and adds one byte. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Float.Examples

def size (pad : Bool) : Nat := if pad then 19 else 18

def header (pad : Bool) : List UInt8 :=
  let code := if pad then 38 else 36
  [21, 6, 21, code, 21, code, 92, 21, 10, 21, 2, 21, 10, 21, 18, 21, 4, 21, 0, 18, 28, 0, 0, 0]

def raw (pad : Bool) : List UInt8 :=
  [0, 69, 33, 0, 0, 35, 67, 0, 0, 193, 197, 0, 128, 127, 255, 0] ++ if pad then [0] else []

def source (tail : List UInt8) (pad : Bool) : Bytes :=
  .ofList ([80, 65, 82, 49] ++ header pad ++ [3, 29] ++ raw pad ++ tail)

def frame (pad : Bool) : Page.Frame :=
  ⟨⟨size pad, size pad, none, .dataV2 ⟨5, 1, 5, 9, 2, 0, false⟩⟩, ⟨4, 28⟩, ⟨28, 28 + size pad⟩⟩

def slots : List (Option UInt32) :=
  [some 0x80000000, none, some 0x7fc12345, some 0xffc54321, some 0]

def leaf : Footer.SchemaElement := ⟨some .float, none, some .optional, "f", none⟩

def framing : Page.Limits := ⟨24, 1, {}⟩

def limits (pad : Bool) : ByteStreamSplitPage.Limits :=
  ⟨⟨size pad, size pad, ⟨5, 2⟩, 0⟩, ⟨4, size pad - 2, 4⟩⟩

def columnLimits : FlatColumn.Limits := ⟨framing, 42, 18, 5⟩

def metadata : Footer.ColumnMetadata :=
  ⟨.float, [3, 9], ["f"], 0, 5, 42, 42, 4, none, none, none, none⟩

end Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Float.Examples
