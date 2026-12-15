module

public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Float.Defs

/-! Independent BYTE_STREAM_SPLIT evidence for physical signed 32-bit integers. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int32

/-- Byte j of word i occurs at j × N + i. The four lanes fill the
entire value section. This wire rule has no reader limits. -/
def Lanes (raw : List UInt8) (words : List Int32) : Prop :=
  raw = V2Float.lanes (words.map Int32.toUInt32)

/-- A bounded flat codec-0 page. The shared tag-9 sections bind the raw
definition mask and CRC-free V2 header. Only present slots occupy lanes.
Compact header bytes and the enclosing span are supplied by HeaderWire. -/
structure FrameSlots (l : Limits) (layout : FlatColumn.Layout) (s : Bytes) (f : Page.Frame)
    (xs : List (Option Int32)) : Prop where
  sections : ∃ raw, V2Float.Sections l.page layout s f (xs.map Option.isSome) raw ∧
    Lanes raw (xs.filterMap id)
  width : 4 ≤ l.scalars.width
  values : (xs.filterMap id).length ≤ l.scalars.values
  bytes : 4 * (xs.filterMap id).length ≤ l.scalars.bytes

end Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int32
