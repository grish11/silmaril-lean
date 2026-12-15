module

public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Float.Defs

/-! Independent BYTE_STREAM_SPLIT evidence for binary64 words. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Double

/-- Byte j of word i occurs at j × N + i. The eight lanes fill the
entire value section. This wire rule has no reader limits. -/
structure Lanes (raw : List UInt8) (words : List UInt64) : Prop where
  extent : raw.length = 8 * words.length
  order : ByteStreamSplit.LaneOrder 8 words.length (.ofList raw) (words.map Plain.writeUInt64Word)

/-- A bounded flat codec-0 page. The shared tag-9 sections bind the raw
definition mask and CRC-free V2 header. Only present slots occupy lanes.
Compact header bytes and the enclosing span are supplied by HeaderWire. -/
structure FrameSlots (l : Limits) (layout : FlatColumn.Layout) (s : Bytes) (f : Page.Frame)
    (xs : List (Option UInt64)) : Prop where
  sections : ∃ raw, V2Float.Sections l.page layout s f (xs.map Option.isSome) raw ∧
    Lanes raw (xs.filterMap id)
  width : 8 ≤ l.scalars.width
  values : (xs.filterMap id).length ≤ l.scalars.values
  bytes : 8 * (xs.filterMap id).length ≤ l.scalars.bytes

end Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Double
