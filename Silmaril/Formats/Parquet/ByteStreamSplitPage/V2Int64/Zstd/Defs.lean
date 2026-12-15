module

public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Defs
public import Silmaril.Formats.Parquet.PageBody.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Zstd.Defs

/-! Independent flat V2 BYTE_STREAM_SPLIT evidence under column codec 6. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Zstd

open FlatColumn.Zstd (CompressionLimits)

inductive Error where
  | schemaMismatch
  | unsupportedVersion
  | page (cause : FlatColumn.Zstd.Error)
  | scalar (cause : ByteStreamSplit.Error)
  | slots (cause : FlatPage.Error)
  deriving DecidableEq, Repr

/-- Opt-in page callback. The caller supplies the matched physical leaf and page
parameters. The column limits in the shared preparation record are unused here. -/
def decode (z : CompressionLimits) (leaf : Footer.SchemaElement) (a : ScalarPage.Parameters)
    (l : Limits) (body : Bytes) : Except Error (List (Option Int64)) := do
  if leaf.physicalType ≠ some .int64 ∨ leaf.numChildren.getD 0 ≠ 0 then throw .schemaMismatch
  unless a.version matches .v2 .. do throw .unsupportedVersion
  let p ← (FlatColumn.Zstd.prepareFor 9 ⟨{}, l.page, z⟩ a body).mapError .page
  let vs ← (ByteStreamSplit.decode .int64 l.scalars (p.mask.count true) p.scalars).mapError .scalar
  (FlatPage.reconstruct p.mask vs).mapError .slots

/-- One dictionary-free standard frame at the actual output and command
budgets, or the identical raw bytes. The frame grammar includes the
original descriptor, complete block chain and exact checksum trailer. -/
def Suffix (z : CompressionLimits) (compressed : Bool) (stored raw : List UInt8) : Prop :=
  if compressed then
    ∃ h, Compression.Zstd.Format.Admitted ⟨raw.length, z.commandsPerBlock⟩ stored raw h ∧
      h.windowSize ≤ z.window
  else raw = stored

/-- The flag is the Compact projection (absent means true). Only the suffix
is codec-covered. Both page sizes include the same raw definition prefix. -/
def Sections (z : CompressionLimits) (l : ScalarPage.Limits) (layout : FlatColumn.Layout) (s : Bytes) (f : Page.Frame)
    (mask : List Bool) (raw : List UInt8) : Prop :=
  ∃ (defs : Bytes) (flat : FlatPage.Layout) (flag : Bool) (encoded : List UInt8),
    let n := mask.length
    let stored := defs.length + encoded.length
    let expanded := defs.length + raw.length
    f.value = ⟨expanded, stored, none, .dataV2 ⟨n, mask.count false, n, 9, defs.length, 0, flag⟩⟩ ∧
    (FlatColumn.frameBody s f).toList = defs.toList ++ encoded ∧
    Suffix z flag encoded raw ∧
    layout.levels.layout? = some flat ∧ FlatPage.MaskWire flat n defs mask ∧
    stored < 2^31 ∧ expanded < 2^31 ∧ stored ≤ l.compressedBytes ∧ expanded ≤ l.uncompressedBytes ∧
    n < Hybrid.runLimit ∧ n ≤ l.levels.values ∧ defs.length ≤ l.levels.bytes

/-- Separate scalar limits apply to the unpadded lanes of present words only.
The caller supplies the physical leaf and layout. No footer or annotation is inferred. -/
structure FrameSlots (z : CompressionLimits) (l : Limits) (layout : FlatColumn.Layout) (s : Bytes) (f : Page.Frame)
    (xs : List (Option Int64)) : Prop where
  sections : ∃ raw, Sections z l.page layout s f (xs.map Option.isSome) raw ∧ Lanes raw (xs.filterMap id)
  width : 8 ≤ l.scalars.width
  values : (xs.filterMap id).length ≤ l.scalars.values
  bytes : 8 * (xs.filterMap id).length ≤ l.scalars.bytes

end Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Zstd
