module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.ExampleBytes
public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Lz4Raw.ExampleBytes

/-! Unchanged PyArrow 26.0.1 file with a compressed page at [4, 44)
and a raw page at [44, 86). The optional INT64 leaf has cuts [5, 3]. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Examples

open Silmaril.Relational
export V2SplitInt64.Examples (schema root creator creatorBytes header raw)

def offset (later : Bool) : Nat := if later then 44 else 4
def offsetCode (later : Bool) : UInt8 := if later then 88 else 8
def rows (later : Bool) : Nat := if later then 3 else 5
def stored (later : Bool) : Nat := if later then 42 else 40
def expanded (later : Bool) : Nat := if later then 42 else 58
def code (n : Nat) : UInt8 := UInt8.ofNat (2 * n)

def chunk (later : Bool) : Footer.ColumnChunk :=
  ⟨0, ⟨.int64, [3, 9], ["i"], 7, rows later, expanded later, stored later, offset later, none, none, none, none⟩,
    none, none, none, none⟩
def rg (later : Bool) : Footer.RowGroup :=
  ⟨[chunk later], expanded later, rows later, some (offset later), some (stored later)⟩
def metadata : Footer.Metadata :=
  ⟨2, [root, leaf ("i", .optional)], 8, [rg false, rg true], some creator⟩

def columnBytes (later : Bool) : List UInt8 :=
  [21, 4, 25, 37, 6, 18, 25, 24, 1, 105, 21, 14, 22, code (rows later), 22, code (expanded later),
   22, code (stored later), 38, offsetCode later, 73, 28, 21, 0, 21, 18, 21, 2, 0,
   60, 41, 6, 25, 38, 2, code (rows later - 1), 0, 0]

def groupBytes (later : Bool) : List UInt8 :=
  [25, 28, 38, 0, 28] ++ columnBytes later ++
    [0, 22, code (expanded later), 22, code (rows later), 38, offsetCode later, 22, code (stored later), 0]

def footer : List UInt8 :=
  [21, 4, 25, 44, 53, 0, 24, 6, 115, 99, 104, 101, 109, 97, 21, 2, 0,
   21, 4, 37, 2, 24, 1, 105, 0, 22, 16, 25, 44] ++ groupBytes false ++ groupBytes true ++
    [40, 32] ++ creatorBytes ++ [25, 28, 28, 0, 0, 0]

def frame (later bad : Bool) : Page.Frame :=
  if later then ⟨(V2SplitInt64.Examples.frame true bad).value, ⟨44, 68⟩, ⟨68, 86⟩⟩
  else ByteStreamSplitPage.V2Int64.Lz4Raw.Examples.frame true (some true)

/-- The synthetic derivative changes the second null count at byte 54 and
the definition bits at byte 69. Its two-word raw suffix remains intact. -/
def tail (bad : Bool) : List UInt8 :=
  header bad ++ [3, if bad then 7 else 5] ++ raw true ++ footer ++ [175, 0, 0, 0, 80, 65, 82, 49]

def source (bad : Bool) : Bytes :=
  ByteStreamSplitPage.V2Int64.Lz4Raw.Examples.source (tail bad) true (some true)

def slots (later : Bool) : List (Option Int64) :=
  if later then V2SplitInt64.Examples.slots true else ByteStreamSplitPage.V2Int64.Lz4Raw.Examples.words true

def batch (later : Bool) : Scan.Columns schema Cell :=
  ⟨rows later, fun _ => slots later, fun _ => by cases later <;> rfl⟩

def limits : Limits :=
  ⟨⟨{ footer.maxFooterBytes := 175 }, ⟨⟨24, 1, {}⟩, 58, 34, 5⟩, 5⟩, ⟨18, 34⟩, 269, 2, 8, 8⟩

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Examples
