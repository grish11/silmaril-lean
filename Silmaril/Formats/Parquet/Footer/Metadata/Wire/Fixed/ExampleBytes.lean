module

public import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Fixed.Defs

/-! Unchanged PyArrow 26.0.1 width-3 chunks at [4, 36) and [36, 68).
The footer at [68, 245) spells the root repetition REQUIRED. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.Footer.Wire.Fixed.Examples

def leaf : SchemaElement := ⟨some .fixedLenByteArray, some 3, some .optional, "f", none⟩
def root : Footer.SchemaElement := ⟨none, none, some .required, "schema", some 1⟩
def creator := "parquet-cpp-arrow version 26.0.1"

def offset (later : Bool) : Nat := if later then 36 else 4
def offsetCode (later : Bool) : UInt8 := if later then 72 else 8

def chunk (later : Bool) : Footer.ColumnChunk :=
  ⟨0, ⟨.fixedLenByteArray, [3, 9], ["f"], 0, 3, 32, 32, offset later, none, none, none, none⟩,
    none, none, none, none⟩
def rg (later : Bool) : Footer.RowGroup := ⟨[chunk later], 32, 3, some (offset later), some 32⟩
def metadata : Footer.Metadata :=
  ⟨2, [root, leaf], 6, [rg false, rg true], some creator⟩

def columnBytes (later : Bool) : List UInt8 :=
  [21, 14, 25, 37, 6, 18, 25, 24, 1, 102, 21, 0, 22, 6, 22, 64, 22, 64, 38, offsetCode later,
   73, 28, 21, 0, 21, 18, 21, 2, 0, 60, 41, 6, 25, 38, 2, 4, 0, 0]

def groupBytes (later : Bool) : List UInt8 :=
  [25, 28, 38, 0, 28] ++ columnBytes later ++ [0, 22, 64, 22, 6, 38, offsetCode later, 22, 64, 0]

def creatorBytes : List UInt8 :=
  [112, 97, 114, 113, 117, 101, 116, 45, 99, 112, 112, 45, 97, 114, 114, 111, 119,
   32, 118, 101, 114, 115, 105, 111, 110, 32, 50, 54, 46, 48, 46, 49]

def footer : List UInt8 :=
  [21, 4, 25, 44, 53, 0, 24, 6, 115, 99, 104, 101, 109, 97, 21, 2, 0,
   21, 14, 21, 6, 21, 2, 24, 1, 102, 0, 22, 12, 25, 44] ++ groupBytes false ++ groupBytes true ++
    [40, 32] ++ creatorBytes ++ [25, 28, 28, 0, 0, 0]

def header (bad : Bool) : List UInt8 :=
  [21, 6, 21, 16, 21, 16, 92, 21, 6, 21, if bad then 0 else 2, 21, 6, 21, 18, 21, 4, 21, 0, 18, 28, 0, 0, 0]

def raw (later : Bool) : List UInt8 :=
  if later then [127, 85, 66, 51, 0, 17] else [0, 128, 255, 0, 1, 254]

/-- Synthetic corruption changes the second null count and definition mask
at offsets 46 and 61. The original footer and all lane bytes are unchanged. -/
def source (bad : Bool) : Bytes :=
  .ofList ([80, 65, 82, 49] ++ header false ++ [3, 5] ++ raw false ++
    header bad ++ [3, if bad then 7 else 5] ++ raw true ++ footer ++ [177, 0, 0, 0, 80, 65, 82, 49])

def limits : Snapshot.Limits := {footer.maxFooterBytes := 177}

/-- Synthetic two-leaf metadata for width and position comparisons only. -/
def neighbor : SchemaElement := ⟨some .fixedLenByteArray, some 7, some .required, "g", none⟩

def twoLeaves : List SchemaElement := [{root with numChildren := some 2}, leaf, neighbor]

end Silmaril.Formats.Parquet.Footer.Wire.Fixed.Examples
