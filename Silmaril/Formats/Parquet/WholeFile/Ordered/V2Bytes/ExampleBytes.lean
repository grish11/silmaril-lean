module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Defs

/-! Two unchanged PyArrow 26.0.1 row groups at [4, 53) and [53, 102).
The Compact footer at [102, 281) spells the root repetition REQUIRED. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Examples

open Silmaril.Relational

def schema : Schema := ⟨1, fun _ => ("b", .optional)⟩
def root : Footer.SchemaElement := ⟨none, none, some .required, "schema", some 1⟩
def creator := "parquet-cpp-arrow version 26.0.1"

def offset (later : Bool) : Nat := if later then 53 else 4
def offsetCode (later : Bool) : UInt8 := if later then 106 else 8
def octet (later : Bool) : UInt8 := if later then 128 else 255

def chunk (later : Bool) : Footer.ColumnChunk :=
  ⟨0, ⟨.byteArray, [3, 7], ["b"], 0, 3, 49, 49, offset later, none, none, none, none⟩,
    none, none, none, none⟩
def rg (later : Bool) : Footer.RowGroup := ⟨[chunk later], 49, 3, some (offset later), some 49⟩
def metadata : Footer.Metadata :=
  ⟨2, [root, leaf ("b", .optional)], 6, [rg false, rg true], some creator⟩

def columnBytes (later : Bool) : List UInt8 :=
  [21, 12, 25, 37, 6, 14, 25, 24, 1, 98, 21, 0, 22, 6, 22, 98, 22, 98, 38, offsetCode later,
   73, 28, 21, 0, 21, 14, 21, 2, 0, 60, 22, 8, 25, 6, 25, 38, 2, 4, 0, 0]

def groupBytes (later : Bool) : List UInt8 :=
  [25, 28, 38, 0, 28] ++ columnBytes later ++ [0, 22, 98, 22, 6, 38, offsetCode later, 22, 98, 0]

def creatorBytes : List UInt8 :=
  [112, 97, 114, 113, 117, 101, 116, 45, 99, 112, 112, 45, 97, 114, 114, 111, 119,
   32, 118, 101, 114, 115, 105, 111, 110, 32, 50, 54, 46, 48, 46, 49]

def footer : List UInt8 :=
  [21, 4, 25, 44, 53, 0, 24, 6, 115, 99, 104, 101, 109, 97, 21, 2, 0,
   21, 12, 37, 2, 24, 1, 98, 0, 22, 12, 25, 44] ++ groupBytes false ++ groupBytes true ++
    [40, 32] ++ creatorBytes ++ [25, 28, 28, 0, 0, 0]

def header : List UInt8 :=
  [21, 6, 21, 50, 21, 50, 92, 21, 6, 21, 2, 21, 6, 21, 14, 21, 4, 21, 0, 18, 28, 0, 0, 0]

def frame (later : Bool) : Page.Frame :=
  let start := offset later
  ⟨⟨25, 25, none, .dataV2 ⟨3, 1, 3, 7, 2, 0, false⟩⟩,
    ⟨start, start + 24⟩, ⟨start + 24, start + 49⟩⟩

def raw (later : Bool) (first : UInt8) : List UInt8 :=
  [128, 1, 4, 2, first, 2, 0, 0, 0, 0, 128, 1, 4, 2, 4, 1, 0, 0, 0, 0, octet later, 97, 98]

/-- Code zero gives the writer bytes. Code two is a synthetic first prefix
of one at absolute byte 83 of the second group. -/
def source (second : UInt8) : Bytes :=
  .ofList ([80, 65, 82, 49] ++ header ++ [3, 5] ++ raw false 0 ++
    header ++ [3, 5] ++ raw true second ++ footer ++ [179, 0, 0, 0, 80, 65, 82, 49])

def slots (later : Bool) : List (Option Bytes) :=
  [some (.ofList [octet later, 97]), none, some (.ofList [octet later, 98])]

def batch (later : Bool) : Scan.Columns schema Cell := ⟨3, fun _ => slots later, fun _ => rfl⟩

def limits : Limits :=
  let p : DeltaBinaryPacked.Limits := ⟨23, 2, 128, 4, 1⟩
  let k : DeltaLengthByteArray.Limits := ⟨{ p with bytes := 13 }, 3, 2⟩
  ⟨{ footer.maxFooterBytes := 179 }, ⟨⟨24, 1, {}⟩, 49, 25, 3⟩,
    ⟨⟨25, 25, ⟨3, 2⟩, 0⟩, p, k, ⟨p, k, 2, 4⟩⟩, 3⟩

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Examples
