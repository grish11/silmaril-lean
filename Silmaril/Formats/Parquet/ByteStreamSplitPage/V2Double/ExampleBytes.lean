module

public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Double.Defs

/-! The original pages occupy [4, 62) and [4, 60) in two PyArrow 26.0.1
files. The short and extra variants are synthetic. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Double.Examples

inductive Variant where
  | original
  | short
  | extra

def layout (opt : Bool) : FlatColumn.Layout := if opt then .optional else .required

def definitions (opt : Bool) : List UInt8 := if opt then [3, 29] else []

def octets : List UInt8 :=
  [0, 205, 84, 0, 0, 171, 118, 0, 0, 137, 152, 0, 0, 103, 186, 0,
   0, 69, 220, 0, 0, 35, 254, 0, 0, 241, 248, 0, 128, 127, 255, 0]

def raw : Variant → List UInt8
  | .original => octets
  | .short => octets.take 31
  | .extra => octets ++ [0]

def rows (opt : Bool) : Nat := if opt then 5 else 4

def nulls (opt : Bool) : Nat := if opt then 1 else 0

def size (opt : Bool) (v : Variant) : Nat := (definitions opt).length + (raw v).length

def header (opt : Bool) (v : Variant) : List UInt8 :=
  let code := UInt8.ofNat (2 * size opt v)
  let n := if opt then 10 else 8
  [21, 6, 21, code, 21, code, 92, 21, n, 21, if opt then 2 else 0, 21, n,
   21, 18, 21, if opt then 4 else 0, 21, 0, 18, 28, 0, 0, 0]

def source (tail : List UInt8) (opt : Bool) (v : Variant) : Bytes :=
  .ofList ([80, 65, 82, 49] ++ header opt v ++ definitions opt ++ raw v ++ tail)

def span (opt : Bool) (v : Variant) : Footer.Span := ⟨4, 28 + size opt v⟩

def frame (opt : Bool) (v : Variant) : Page.Frame :=
  ⟨⟨size opt v, size opt v, none,
    .dataV2 ⟨rows opt, nulls opt, rows opt, 9, (definitions opt).length, 0, false⟩⟩,
    ⟨4, 28⟩, ⟨28, 28 + size opt v⟩⟩

def slots (opt : Bool) : List (Option UInt64) :=
  [some 0x8000000000000000] ++ (if opt then [none] else []) ++
    [some 0x7ff123456789abcd, some 0xfff8fedcba987654, some 0]

def leaf (opt : Bool) : Footer.SchemaElement :=
  ⟨some .double, none, some (layout opt).repetition, "d", none⟩

def framing : Page.Limits := ⟨24, 1, {}⟩

def limits (opt : Bool) (v : Variant) : ByteStreamSplitPage.Limits :=
  ⟨⟨size opt v, size opt v, ⟨rows opt, (definitions opt).length⟩, 0⟩, ⟨4, (raw v).length, 8⟩⟩

end Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Double.Examples
