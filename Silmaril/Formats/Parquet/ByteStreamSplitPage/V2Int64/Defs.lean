module

public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Double.Defs

/-! Independent BYTE_STREAM_SPLIT evidence for physical signed 64-bit integers. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64

/-- Byte j of word i occurs at j × N + i. The eight lanes fill the
entire value section. This wire rule has no reader limits. -/
def Lanes (raw : List UInt8) (words : List Int64) : Prop :=
  V2Double.Lanes raw (words.map Int64.toUInt64)

/-- A bounded flat codec-0 page. The shared tag-9 sections bind the raw
definition mask and CRC-free V2 header. Only present slots occupy lanes.
Compact header bytes and the enclosing span are supplied by HeaderWire. -/
structure FrameSlots (l : Limits) (layout : FlatColumn.Layout) (s : Bytes) (f : Page.Frame)
    (xs : List (Option Int64)) : Prop where
  sections : ∃ raw, V2Float.Sections l.page layout s f (xs.map Option.isSome) raw ∧
    Lanes raw (xs.filterMap id)
  width : 8 ≤ l.scalars.width
  values : (xs.filterMap id).length ≤ l.scalars.values
  bytes : 8 * (xs.filterMap id).length ≤ l.scalars.bytes

end Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64
