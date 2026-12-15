module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Defs

/-! Unchanged PyArrow 26.0.1 INT64 chunks at [4, 46) and [46, 88).
The footer at [88, 263) spells the root repetition REQUIRED. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Examples

open Silmaril.Relational

def schema : Schema := ⟨1, fun _ => ("i", .optional)⟩
def root : Footer.SchemaElement := ⟨none, none, some .required, "schema", some 1⟩
def creator := "parquet-cpp-arrow version 26.0.1"

def offset (later : Bool) : Nat := if later then 46 else 4
def offsetCode (later : Bool) : UInt8 := if later then 92 else 8

def chunk (later : Bool) : Footer.ColumnChunk :=
  ⟨0, ⟨.int64, [3, 9], ["i"], 0, 3, 42, 42, offset later, none, none, none, none⟩,
    none, none, none, none⟩
def rg (later : Bool) : Footer.RowGroup := ⟨[chunk later], 42, 3, some (offset later), some 42⟩
def metadata : Footer.Metadata :=
  ⟨2, [root, leaf ("i", .optional)], 6, [rg false, rg true], some creator⟩

def columnBytes (later : Bool) : List UInt8 :=
  [21, 4, 25, 37, 6, 18, 25, 24, 1, 105, 21, 0, 22, 6, 22, 84, 22, 84, 38, offsetCode later,
   73, 28, 21, 0, 21, 18, 21, 2, 0, 60, 41, 6, 25, 38, 2, 4, 0, 0]

def groupBytes (later : Bool) : List UInt8 :=
  [25, 28, 38, 0, 28] ++ columnBytes later ++ [0, 22, 84, 22, 6, 38, offsetCode later, 22, 84, 0]

def creatorBytes : List UInt8 :=
  [112, 97, 114, 113, 117, 101, 116, 45, 99, 112, 112, 45, 97, 114, 114, 111, 119,
   32, 118, 101, 114, 115, 105, 111, 110, 32, 50, 54, 46, 48, 46, 49]

def footer : List UInt8 :=
  [21, 4, 25, 44, 53, 0, 24, 6, 115, 99, 104, 101, 109, 97, 21, 2, 0,
   21, 4, 37, 2, 24, 1, 105, 0, 22, 12, 25, 44] ++ groupBytes false ++ groupBytes true ++
    [40, 32] ++ creatorBytes ++ [25, 28, 28, 0, 0, 0]

def header (bad : Bool) : List UInt8 :=
  [21, 6, 21, 36, 21, 36, 92, 21, 6, 21, if bad then 0 else 2, 21, 6, 21, 18, 21, 4, 21, 0, 18, 28, 0, 0, 0]

def frame (later bad : Bool) : Page.Frame :=
  let start := offset later
  ⟨⟨18, 18, none, .dataV2 ⟨3, if bad then 0 else 1, 3, 9, 2, 0, false⟩⟩,
    ⟨start, start + 24⟩, ⟨start + 24, start + 42⟩⟩

def raw (later : Bool) : List UInt8 :=
  if later then [17, 0, 50, 0, 84, 0, 118, 0, 152, 0, 186, 0, 220, 0, 254, 0]
  else [0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 128, 127]

/-- The synthetic derivative changes only the second null count at byte 56
and definition bits at byte 71. The two-word suffix is unchanged. -/
def source (bad : Bool) : Bytes :=
  .ofList ([80, 65, 82, 49] ++ header false ++ [3, 5] ++ raw false ++
    header bad ++ [3, if bad then 7 else 5] ++ raw true ++ footer ++ [175, 0, 0, 0, 80, 65, 82, 49])

def slots (later : Bool) : List (Option Int64) :=
  [some (if later then -81985529216486895 else -9223372036854775808), none,
   some (if later then 0 else 9223372036854775807)]

def batch (later : Bool) : Scan.Columns schema Cell := ⟨3, fun _ => slots later, fun _ => rfl⟩

def limits : Limits := ⟨{ footer.maxFooterBytes := 175 }, ⟨⟨24, 1, {}⟩, 42, 18, 3⟩, 3⟩

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Examples
