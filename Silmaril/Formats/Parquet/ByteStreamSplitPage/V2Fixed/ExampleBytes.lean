module

public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Fixed.Defs

/-! The original pages occupy [4, 42) and [4, 40) in PyArrow 26.0.1
files. The all-null page occupies [4, 30). The short, extra and missing
required payloads and both zero-row frames are synthetic. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Fixed.Examples

inductive Variant where
  | original
  | short
  | extra
  | empty
  | zero
  deriving DecidableEq

def layout (opt : Bool) : FlatColumn.Layout := if opt then .optional else .required

def definitions (opt : Bool) (v : Variant) : List UInt8 :=
  if opt && v != .zero then (if v = .empty then [10, 0] else [3, 29]) else []

def octets : List UInt8 :=
  [0, 128, 127, 85, 255, 0, 66, 51, 1, 254, 0, 17]

def raw : Variant → List UInt8
  | .original => octets
  | .short => octets.take 11
  | .extra => octets ++ [0]
  | .empty | .zero => []

def rows (opt : Bool) (v : Variant) : Nat := if v = .zero then 0 else if opt then 5 else 4

def nulls (opt : Bool) (v : Variant) : Nat :=
  if opt && v != .zero then (if v = .empty then 5 else 1) else 0

def size (opt : Bool) (v : Variant) : Nat := (definitions opt v).length + (raw v).length

def header (opt : Bool) (v : Variant) : List UInt8 :=
  let code := UInt8.ofNat (2 * size opt v)
  let n := UInt8.ofNat (2 * rows opt v)
  [21, 6, 21, code, 21, code, 92, 21, n, 21, UInt8.ofNat (2 * nulls opt v), 21, n,
   21, 18, 21, UInt8.ofNat (2 * (definitions opt v).length), 21, 0, 18, 28, 0, 0, 0]

def source (tail : List UInt8) (opt : Bool) (v : Variant) : Bytes :=
  .ofList ([80, 65, 82, 49] ++ header opt v ++ definitions opt v ++ raw v ++ tail)

def span (opt : Bool) (v : Variant) : Footer.Span := ⟨4, 28 + size opt v⟩

def frame (opt : Bool) (v : Variant) : Page.Frame :=
  ⟨⟨size opt v, size opt v, none,
    .dataV2 ⟨rows opt v, nulls opt v, rows opt v, 9, (definitions opt v).length, 0, false⟩⟩,
    ⟨4, 28⟩, ⟨28, 28 + size opt v⟩⟩

def slots (opt : Bool) : List (Option Bytes) :=
  [some (.ofList [0, 255, 1])] ++ (if opt then [none] else []) ++
    [some (.ofList [128, 0, 254]), some (.ofList [127, 66, 0]), some (.ofList [85, 51, 17])]

def expected (opt : Bool) (v : Variant) :=
  if v = .zero then [] else if opt && v == .empty then List.replicate 5 none else slots opt

def leaf (opt : Bool) : Footer.SchemaElement :=
  ⟨some .fixedLenByteArray, some 3, some (layout opt).repetition, "f", none⟩

def framing : Page.Limits := ⟨24, 1, {}⟩

def limits (opt : Bool) (v : Variant) : ByteStreamSplitPage.Limits :=
  ⟨⟨size opt v, size opt v, ⟨rows opt v, (definitions opt v).length⟩, 0⟩,
    ⟨rows opt v - nulls opt v, (raw v).length, 3⟩⟩

end Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Fixed.Examples
