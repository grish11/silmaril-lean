module

public import Silmaril.Formats.Parquet.DeltaPage.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Defs
public import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Defs

@[expose] public section

namespace Silmaril.Formats.Parquet.DeltaPage.V2Packed

/-- Original codec-0 body at a CRC-free flat V2 frame. Only the suffix
after the raw definition bytes is a delta stream. Header serialization
and absolute span bounds come from Page.HeaderWire.ChunkFrames. -/
def Sections (l : ScalarPage.Limits) (layout : FlatColumn.Layout) (s : Bytes) (f : Page.Frame)
    (mask : List Bool) (raw : List UInt8) : Prop :=
  ∃ (defs : Bytes) (flat : FlatPage.Layout) (flag : Bool),
    let n := mask.length
    let size := defs.length + raw.length
    f.value = ⟨size, size, none, .dataV2 ⟨n, mask.count false, n, 5, defs.length, 0, flag⟩⟩ ∧
    (FlatColumn.frameBody s f).toList = defs.toList ++ raw ∧
    layout.levels.layout? = some flat ∧ FlatPage.MaskWire flat n defs mask ∧
    size < 2^31 ∧ size ≤ l.compressedBytes ∧ size ≤ l.uncompressedBytes ∧
    n < Hybrid.runLimit ∧ n ≤ l.levels.values ∧ defs.length ≤ l.levels.bytes

/-- A null supplies only a level. The entire scalar stream accounts for
the ordered present slots, with a fresh first value and delta chain per page. -/
def FrameSlots (p : DeltaBinaryPacked.Physical) (l : Limits) (layout : FlatColumn.Layout)
    (s : Bytes) (f : Page.Frame) (xs : List (Option p.Value)) : Prop :=
  ∃ x : DeltaBinaryPacked.Stream,
    Sections l.page layout s f (xs.map Option.isSome) x.wire ∧
    x.wire.length ≤ l.binaryPacked.bytes ∧
    x.Valid p l.binaryPacked (xs.filterMap id).length ∧
    xs.filterMap id = x.reconstruct p

end Silmaril.Formats.Parquet.DeltaPage.V2Packed
