module

public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Defs

/-! The original pages occupy [4, 62) and [4, 60) in PyArrow 26.0.1
files. The all-null page occupies [4, 30). The short, extra and empty
required variants are synthetic. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Examples

inductive Variant where
  | original
  | short
  | extra
  | empty
  deriving DecidableEq

def layout (opt : Bool) : FlatColumn.Layout := if opt then .optional else .required

def definitions (opt : Bool) (v : Variant) : List UInt8 :=
  if opt then (if v = .empty then [10, 0] else [3, 29]) else []

def octets : List UInt8 :=
  [0, 255, 17, 0, 0, 255, 50, 0, 0, 255, 84, 0, 0, 255, 118, 0,
   0, 255, 152, 0, 0, 255, 186, 0, 0, 255, 220, 0, 128, 127, 254, 0]

def raw : Variant → List UInt8
  | .original => octets
  | .short => octets.take 31
  | .extra => octets ++ [0]
  | .empty => []

def rows (opt : Bool) : Nat := if opt then 5 else 4

def nulls (opt : Bool) (v : Variant) : Nat :=
  if opt then (if v = .empty then 5 else 1) else 0

def size (opt : Bool) (v : Variant) : Nat := (definitions opt v).length + (raw v).length

def header (opt : Bool) (v : Variant) : List UInt8 :=
  let code := UInt8.ofNat (2 * size opt v)
  let n := if opt then 10 else 8
  [21, 6, 21, code, 21, code, 92, 21, n, 21, UInt8.ofNat (2 * nulls opt v), 21, n,
   21, 18, 21, UInt8.ofNat (2 * (definitions opt v).length), 21, 0, 18, 28, 0, 0, 0]

def source (tail : List UInt8) (opt : Bool) (v : Variant) : Bytes :=
  .ofList ([80, 65, 82, 49] ++ header opt v ++ definitions opt v ++ raw v ++ tail)

def span (opt : Bool) (v : Variant) : Footer.Span := ⟨4, 28 + size opt v⟩

def frame (opt : Bool) (v : Variant) : Page.Frame :=
  ⟨⟨size opt v, size opt v, none,
    .dataV2 ⟨rows opt, nulls opt v, rows opt, 9, (definitions opt v).length, 0, false⟩⟩,
    ⟨4, 28⟩, ⟨28, 28 + size opt v⟩⟩

def slots (opt : Bool) : List (Option Int64) :=
  [some (-9223372036854775808)] ++ (if opt then [none] else []) ++
    [some 9223372036854775807, some (-81985529216486895), some 0]

def expected (opt : Bool) (v : Variant) :=
  if opt && v == .empty then List.replicate 5 none else slots opt

def leaf (opt : Bool) : Footer.SchemaElement :=
  ⟨some .int64, none, some (layout opt).repetition, "i", none⟩

def framing : Page.Limits := ⟨24, 1, {}⟩

def limits (opt : Bool) (v : Variant) : ByteStreamSplitPage.Limits :=
  ⟨⟨size opt v, size opt v, ⟨rows opt, (definitions opt v).length⟩, 0⟩, ⟨rows opt - nulls opt v, (raw v).length, 8⟩⟩

end Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Examples
