module

public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Float.Defs

/-! Independent V2 BYTE_STREAM_SPLIT evidence for opaque FIXED_LEN_BYTE_ARRAY cells. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Fixed

/-- The caller supplies the physical leaf and its flat repetition. The
checked selector requires a positive signed-i32 byte length. -/
structure Leaf (leaf : Footer.SchemaElement) (layout : FlatColumn.Layout) (width : Nat) : Prop where
  physical : leaf.physicalType = some .fixedLenByteArray
  arity : leaf.numChildren.getD 0 = 0
  repetition : leaf.repetition = some layout.repetition
  declared : leaf.typeLength = some (width : Int)
  positive : 0 < width
  bounded : width < ByteStreamSplit.signedSizeLimit

/-- For N present cells, byte j of cell i occupies position j × N + i.
The cells and suffix have exact lengths. No byte is interpreted numerically. -/
def Lanes (width : Nat) (raw : List UInt8) (cells : List Bytes) : Prop :=
  raw.length = width * cells.length ∧
    ∀ i : Fin cells.length, cells[i.val].length = width ∧
      ∀ j : Fin width, cells[i.val].toList[j.val]? = raw[j.val * cells.length + i.val]?

/-- The shared codec-0 V2 sections bind the original raw definitions,
slot mask and value suffix. Lanes restart on each page. -/
structure FrameSlots (width : Nat) (l : Limits) (layout : FlatColumn.Layout)
    (s : Bytes) (f : Page.Frame) (xs : List (Option Bytes)) : Prop where
  sections : ∃ raw, V2Float.Sections l.page layout s f (xs.map Option.isSome) raw ∧
    Lanes width raw (xs.filterMap id)
  widthCap : width ≤ l.scalars.width
  values : (xs.filterMap id).length ≤ l.scalars.values
  bytes : width * (xs.filterMap id).length ≤ l.scalars.bytes

end Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Fixed
