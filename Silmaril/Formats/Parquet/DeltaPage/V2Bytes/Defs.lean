module

public import Silmaril.Formats.Parquet.DeltaPage.Defs
public import Silmaril.Formats.Parquet.DeltaByteArray.Wire.Defs
public import Silmaril.Formats.Parquet.Footer.Validation.FlatInt32.Defs
public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Column.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Defs
public import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Defs

@[expose] public section

namespace Silmaril.Formats.Parquet.DeltaPage.V2Bytes

/-- Original codec-0 body at a CRC-free flat V2 frame. Only the suffix
after the raw definition bytes is a delta stream. Header serialization
and absolute span bounds come from Page.HeaderWire.ChunkFrames. -/
def Sections (l : ScalarPage.Limits) (layout : FlatColumn.Layout) (s : Bytes) (f : Page.Frame)
    (mask : List Bool) (raw : List UInt8) : Prop :=
  ∃ (defs : Bytes) (flat : FlatPage.Layout) (flag : Bool),
    let n := mask.length
    let size := defs.length + raw.length
    f.value = ⟨size, size, none, .dataV2 ⟨n, mask.count false, n, 7, defs.length, 0, flag⟩⟩ ∧
    (FlatColumn.frameBody s f).toList = defs.toList ++ raw ∧
    layout.levels.layout? = some flat ∧ FlatPage.MaskWire flat n defs mask ∧
    size < 2^31 ∧ size ≤ l.compressedBytes ∧ size ≤ l.uncompressedBytes ∧
    n < Hybrid.runLimit ∧ n ≤ l.levels.values ∧ defs.length ≤ l.levels.bytes

/-- Each frame reconstructs exactly the present slots starting from empty.
No prefix count, suffix length or suffix payload is assigned to a null. -/
def FrameSlots (l : Limits) (layout : FlatColumn.Layout)
    (s : Bytes) (f : Page.Frame) (xs : List (Option Bytes)) : Prop :=
  ∃ raw, Sections l.page layout s f (xs.map Option.isSome) raw ∧
    DeltaByteArray.Wire l.byteArray (xs.filterMap id).length raw (xs.filterMap id)

/-- Use with the existing uncompressed reader at a bound BYTE_ARRAY ordinal. -/
def policy : FlatColumn.Policy := ⟨7, .v2Only⟩

def decodePage (l : Limits) (layout : FlatColumn.Layout) : FlatColumn.DecodePage Bytes (Option Error) :=
  fun _ m h body =>
    match FlatColumn.pageParameters layout m.codec h with
    | none => .error none
    | some a => (DeltaPage.decode .byteArray a l body).mapError some

/-- The local declaration checks and original frames of one chunk. The
expanded total is capped, without asserting aggregate size equality. -/
structure Chunk (col : FlatColumn.Limits) (l : Limits) (s : Bytes) (layout : FlatColumn.Layout)
    (g : Footer.RowGroup) (m : Footer.ColumnMetadata) (xs : List (Option Bytes)) : Prop where
  count : m.numValues = g.numRows
  codec : m.codec = 0
  declared : 7 ∈ m.encodings
  tags : ∀ t ∈ m.encodings, t = 7 ∨ t = 3
  dictionary : m.dictionaryPageOffset = none
  index : m.indexPageOffset = none
  stored : m.totalCompressedSize ≤ (col.maxChunkBytes : Int)
  expanded : m.totalUncompressedSize ≤ (col.maxChunkBytes : Int)
  rows : g.numRows.toNat ≤ col.maxRows
  length : xs.length = g.numRows.toNat
  pages : ∃ fs parts,
    Page.HeaderWire.ChunkFrames col.framing s (Int32ByteArrayGroup.V2Plain.dataSpan m) fs ∧
    List.Forall₂ (fun f slots => FrameSlots l layout s f slots ∧ f.value.compressedSize ≤ col.maxPageBytes)
      fs parts ∧ xs = parts.flatten

end Silmaril.Formats.Parquet.DeltaPage.V2Bytes
