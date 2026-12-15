module

public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Defs
public import Silmaril.Formats.Parquet.PageBody.Defs

/-! Independent CRC-free flat V2 BYTE_STREAM_SPLIT evidence under column codec 7.
The suffix uses one raw LZ4 block. Codec 5 (legacy Hadoop framing) is separate. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Lz4Raw

/-- The flag is the Compact projection (absent means true). Only the suffix
is codec-covered. Both page sizes include the same raw definition prefix. -/
def Sections (l : ScalarPage.Limits) (layout : FlatColumn.Layout) (s : Bytes) (f : Page.Frame)
    (mask : List Bool) (raw : List UInt8) : Prop :=
  ∃ (defs : Bytes) (flat : FlatPage.Layout) (flag : Bool) (encoded : List UInt8),
    let n := mask.length
    let stored := defs.length + encoded.length
    let expanded := defs.length + raw.length
    f.value = ⟨expanded, stored, none, .dataV2 ⟨n, mask.count false, n, 9, defs.length, 0, flag⟩⟩ ∧
    (FlatColumn.frameBody s f).toList = defs.toList ++ encoded ∧
    PageBody.Expands (if flag then .lz4Raw else .uncompressed) encoded raw ∧
    layout.levels.layout? = some flat ∧ FlatPage.MaskWire flat n defs mask ∧
    stored < 2^31 ∧ expanded < 2^31 ∧ stored ≤ l.compressedBytes ∧ expanded ≤ l.uncompressedBytes ∧
    n < Hybrid.runLimit ∧ n ≤ l.levels.values ∧ defs.length ≤ l.levels.bytes

/-- Separate scalar limits apply to the unpadded lanes of present words only.
The caller supplies the physical leaf and layout. No footer or annotation is inferred. -/
structure FrameSlots (l : Limits) (layout : FlatColumn.Layout) (s : Bytes) (f : Page.Frame)
    (xs : List (Option Int64)) : Prop where
  sections : ∃ raw, Sections l.page layout s f (xs.map Option.isSome) raw ∧ Lanes raw (xs.filterMap id)
  width : 8 ≤ l.scalars.width
  values : (xs.filterMap id).length ≤ l.scalars.values
  bytes : 8 * (xs.filterMap id).length ≤ l.scalars.bytes

end Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Lz4Raw
