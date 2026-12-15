module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Defs

/-! Unchanged PyArrow 26.0.1 INT32 chunks at [4, 38) and [38, 72).
The footer at [72, 247) spells the root repetition REQUIRED. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Examples

open Silmaril.Relational

def schema : Schema := ⟨1, fun _ => ("i", .optional)⟩
def root : Footer.SchemaElement := ⟨none, none, some .required, "schema", some 1⟩
def creator := "parquet-cpp-arrow version 26.0.1"

def offset (later : Bool) : Nat := if later then 38 else 4
def offsetCode (later : Bool) : UInt8 := if later then 76 else 8

def chunk (later : Bool) : Footer.ColumnChunk :=
  ⟨0, ⟨.int32, [3, 9], ["i"], 0, 3, 34, 34, offset later, none, none, none, none⟩,
    none, none, none, none⟩
def rg (later : Bool) : Footer.RowGroup := ⟨[chunk later], 34, 3, some (offset later), some 34⟩
def metadata : Footer.Metadata :=
  ⟨2, [root, leaf ("i", .optional)], 6, [rg false, rg true], some creator⟩

def columnBytes (later : Bool) : List UInt8 :=
  [21, 2, 25, 37, 6, 18, 25, 24, 1, 105, 21, 0, 22, 6, 22, 68, 22, 68, 38, offsetCode later,
   73, 28, 21, 0, 21, 18, 21, 2, 0, 60, 41, 6, 25, 38, 2, 4, 0, 0]

def groupBytes (later : Bool) : List UInt8 :=
  [25, 28, 38, 0, 28] ++ columnBytes later ++ [0, 22, 68, 22, 6, 38, offsetCode later, 22, 68, 0]

def creatorBytes : List UInt8 :=
  [112, 97, 114, 113, 117, 101, 116, 45, 99, 112, 112, 45, 97, 114, 114, 111, 119,
   32, 118, 101, 114, 115, 105, 111, 110, 32, 50, 54, 46, 48, 46, 49]

def footer : List UInt8 :=
  [21, 4, 25, 44, 53, 0, 24, 6, 115, 99, 104, 101, 109, 97, 21, 2, 0,
   21, 2, 37, 2, 24, 1, 105, 0, 22, 12, 25, 44] ++ groupBytes false ++ groupBytes true ++
    [40, 32] ++ creatorBytes ++ [25, 28, 28, 0, 0, 0]

def header (bad : Bool) : List UInt8 :=
  [21, 6, 21, 20, 21, 20, 92, 21, 6, 21, if bad then 0 else 2, 21, 6, 21, 18, 21, 4, 21, 0, 18, 28, 0, 0, 0]

def frame (later bad : Bool) : Page.Frame :=
  let start := offset later
  ⟨⟨10, 10, none, .dataV2 ⟨3, if bad then 0 else 1, 3, 9, 2, 0, false⟩⟩,
    ⟨start, start + 24⟩, ⟨start + 24, start + 34⟩⟩

def raw (later : Bool) : List UInt8 :=
  if later then [153, 0, 186, 0, 220, 0, 254, 0] else [0, 255, 0, 255, 0, 255, 128, 127]

/-- The synthetic derivative changes only the second null count at byte 48
and definition bits at byte 63. The two-word suffix is unchanged. -/
def source (bad : Bool) : Bytes :=
  .ofList ([80, 65, 82, 49] ++ header false ++ [3, 5] ++ raw false ++
    header bad ++ [3, if bad then 7 else 5] ++ raw true ++ footer ++ [175, 0, 0, 0, 80, 65, 82, 49])

def slots (later : Bool) : List (Option Int32) :=
  [some (if later then -19088743 else -2147483648), none, some (if later then 0 else 2147483647)]

def batch (later : Bool) : Scan.Columns schema Cell := ⟨3, fun _ => slots later, fun _ => rfl⟩

def limits : Limits := ⟨{ footer.maxFooterBytes := 175 }, ⟨⟨24, 1, {}⟩, 34, 10, 3⟩, 3⟩

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Examples
