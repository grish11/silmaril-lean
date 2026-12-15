module

public import Silmaril.Formats.Parquet.MixedBooleanFloat.Defs
public import Silmaril.Formats.Parquet.Footer.Validation.FlatInt32.Defs
public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Column.Defs
public import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Defs
import Silmaril.Prelude.Bytes.Digits.Thms

/-! Independent codec-0 BYTE_STREAM_SPLIT evidence. FLOAT values are
IEEE 754 binary32 words throughout. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Float

/-- One little-endian byte from each present word, in order. -/
def lane (words : List UInt32) (j : Fin 4) : List UInt8 :=
  words.map fun w => (Plain.writeUInt32Word w)[j.val]'(by
    rw [Plain.writeUInt32Word, KBytes.length_unpack]
    exact j.isLt)

/-- Concatenate the four lanes without length words or padding. -/
def lanes (words : List UInt32) : List UInt8 := (List.ofFn (lane words)).flatten

/-- Raw definitions precede the value section. Either V2 flag selects
the same bytes under codec 0. Compact framing is supplied separately. -/
def Sections (l : ScalarPage.Limits) (layout : FlatColumn.Layout) (s : Bytes) (f : Page.Frame)
    (mask : List Bool) (raw : List UInt8) : Prop :=
  ∃ (defs : Bytes) (flat : FlatPage.Layout) (flag : Bool),
    let n := mask.length
    let size := defs.length + raw.length
    f.value = ⟨size, size, none, .dataV2 ⟨n, mask.count false, n, 9, defs.length, 0, flag⟩⟩ ∧
    (FlatColumn.frameBody s f).toList = defs.toList ++ raw ∧
    layout.levels.layout? = some flat ∧ FlatPage.MaskWire flat n defs mask ∧
    size < 2^31 ∧ size ≤ l.compressedBytes ∧ size ≤ l.uncompressedBytes ∧
    n < Hybrid.runLimit ∧ n ≤ l.levels.values ∧ defs.length ≤ l.levels.bytes

/-- Nulls contribute only to the mask. Lane numbering restarts per page. -/
structure FrameSlots (l : Limits) (layout : FlatColumn.Layout) (s : Bytes) (f : Page.Frame)
    (xs : List (Option UInt32)) : Prop where
  sections : Sections l.page layout s f (xs.map Option.isSome) (lanes (xs.filterMap id))
  width : 4 ≤ l.scalars.width
  values : (xs.filterMap id).length ≤ l.scalars.values
  bytes : 4 * (xs.filterMap id).length ≤ l.scalars.bytes

/-- Numerical limits used by the existing optional FLOAT callback. -/
def pageLimits (col : FlatColumn.Limits) : Limits :=
  ⟨⟨col.maxPageBytes, col.maxPageBytes, ⟨col.maxRows, col.maxPageBytes⟩, 0⟩,
   ⟨col.maxRows, col.maxPageBytes, 4⟩⟩

/-- Local eligibility at an optional FLOAT ordinal. The two chunk totals
are capped separately. No aggregate layout or disjointness is asserted. -/
structure Chunk (col : FlatColumn.Limits) (s : Bytes)
    (g : Footer.RowGroup) (m : Footer.ColumnMetadata) (xs : List (Option UInt32)) : Prop where
  count : m.numValues = g.numRows
  codec : m.codec = 0
  declared : 9 ∈ m.encodings
  tags : ∀ t ∈ m.encodings, t = 9 ∨ t = 3
  dictionary : m.dictionaryPageOffset = none
  index : m.indexPageOffset = none
  stored : m.totalCompressedSize ≤ (col.maxChunkBytes : Int)
  expanded : m.totalUncompressedSize ≤ (col.maxChunkBytes : Int)
  rows : g.numRows.toNat ≤ col.maxRows
  length : xs.length = g.numRows.toNat
  pages : ∃ fs parts,
    Page.HeaderWire.ChunkFrames col.framing s (Int32ByteArrayGroup.V2Plain.dataSpan m) fs ∧
    List.Forall₂ (FrameSlots (pageLimits col) .optional s) fs parts ∧ xs = parts.flatten

end Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Float
