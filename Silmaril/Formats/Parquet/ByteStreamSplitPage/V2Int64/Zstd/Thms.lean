module

public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Zstd.Defs
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms
import Silmaril.Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.Zstd.Payload
import Silmaril.Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.Zstd.Page

public section

namespace Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Zstd

open Compression.Zstd (Header parseHeader)
open FlatColumn.Zstd (CompressionLimits decodePayload)

/-- The independent frame header consumes only its own bytes. -/
theorem header_complete {bytes : List UInt8} {h : Header}
    (wire : Compression.Zstd.Format.HeaderWire bytes h) (rest : List UInt8) :
    parseHeader (bytes ++ rest) = some (h, rest) :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.Zstd.header_complete wire rest

/-- The declarative single-frame grammar suffices at the RFC tree profile.
No successful header or block parse is a premise. -/
theorem frame_complete {l : Compression.Zstd.CheckedFrame.Huffman.Limits} {input raw : List UInt8} {h : Header}
    (tree : l.tree = Compression.Zstd.Format.rfcTree)
    (admit : Compression.Zstd.Format.Admitted ⟨l.frame.output, l.commandsPerBlock⟩ input raw h)
    (size : input.length ≤ l.frame.input) (window : h.windowSize ≤ l.frame.window) :
    Compression.Zstd.CheckedFrame.Huffman.decode l input = .ok raw :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.Zstd.frame_complete tree admit size window

/-- Exact admission of the flag-selected codec-6 or raw suffix at the
actual window, command, output and input bounds. -/
theorem payload_iff {z : CompressionLimits} {b : Payload.Bounds} {flag : Bool}
    {stored raw : List UInt8} :
    decodePayload z b (if flag then 6 else 0) stored = .ok raw ↔
      Suffix z flag stored raw ∧ stored.length = b.compressedSize ∧ raw.length = b.expectedSize ∧
      b.compressedSize ≤ b.compressedLimit ∧ b.expectedSize ≤ b.outputLimit :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.Zstd.payload_iff

variable {z : FlatColumn.Zstd.CompressionLimits} {layout : FlatColumn.Layout} {s : Bytes} {f : Page.Frame}

/-- Forgetting the concrete resource bounds gives the shared page-body expansion. -/
theorem Suffix.expands {flag : Bool} {stored raw : List UInt8} (w : Suffix z flag stored raw) :
    PageBody.Expands (if flag then .zstd else .uncompressed) stored raw := by
  cases flag
  · exact w
  · obtain ⟨h, frame, _⟩ := w; exact ⟨_, h, frame⟩

/-- The native preparation step returns the raw mask and exactly the expanded suffix. -/
theorem prepared {l : ScalarPage.Limits} {mask : List Bool} {raw : List UInt8}
    (w : Sections z l layout s f mask raw) :
    ∃ a, FlatColumn.pageParameters layout 6 f.value = some a ∧ a.encoding = 9 ∧ (a.version matches .v2 ..) = true ∧
      FlatColumn.Zstd.prepareFor 9 ⟨{}, l, z⟩ a (FlatColumn.frameBody s f) = .ok ⟨mask, .ofList raw⟩ :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.Zstd.prepared w

variable {l : Limits} {xs : List (Option Int64)} {leaf : Footer.SchemaElement}

/-- Both sizes count the raw levels once. Only present words occupy expanded lanes. -/
theorem FrameSlots.extent (w : FrameSlots z l layout s f xs) :
    ∃ (h : Page.DataV2) (defs : Bytes) (encoded raw : List UInt8), f.value.kind = .dataV2 h ∧
      h.encoding = 9 ∧ h.repetitionBytes = 0 ∧ h.numRows = xs.length ∧ h.numValues = xs.length ∧
      h.numNulls = (xs.map Option.isSome).count false ∧
      (xs.filterMap id).length = h.numValues - h.numNulls ∧
      f.value.compressedSize = h.definitionBytes + encoded.length ∧
      f.value.uncompressedSize = h.definitionBytes + 8 * (h.numValues - h.numNulls) ∧
      h.definitionBytes = defs.length ∧ (FlatColumn.frameBody s f).toList = defs.toList ++ encoded ∧
      (∃ flat, layout.levels.layout? = some flat ∧ FlatPage.MaskWire flat xs.length defs (xs.map Option.isSome)) ∧
      Suffix z h.isCompressed encoded raw ∧
      Lanes raw (xs.filterMap id) ∧
      (layout = .required → h.definitionBytes = 0 ∧ h.numNulls = 0) :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.Zstd.extent w

/-- A codec-0 witness transfers unchanged when the original V2 flag is false. -/
theorem of_raw (w : ByteStreamSplitPage.V2Int64.FrameSlots l layout s f xs)
    {h : Page.DataV2} (v2 : f.value.kind = .dataV2 h) (flag : h.isCompressed = false) :
    FrameSlots z l layout s f xs :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.Zstd.of_raw w v2 flag

/-- Slot reconstruction preserves null positions and the signed interpretation of all 64 bits. -/
theorem decode_wire (physical : leaf.physicalType = some .int64)
    (arity : leaf.numChildren.getD 0 = 0) (w : FrameSlots z l layout s f xs) :
    xs.length = FlatColumn.pageSlots f.value ∧
    ∃ a, FlatColumn.pageParameters layout 6 f.value = some a ∧
      decode z leaf a l (FlatColumn.frameBody s f) = .ok xs :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.Zstd.decode_wire physical arity w

/-- A valid expansion with too few or too many lane bytes fails the exact scalar extent check. -/
theorem wrong_extent {mask : List Bool} {raw : List UInt8}
    (physical : leaf.physicalType = some .int64) (arity : leaf.numChildren.getD 0 = 0)
    (parts : Sections z l.page layout s f mask raw)
    (width : 8 ≤ l.scalars.width) (values : mask.count true ≤ l.scalars.values)
    (bytes : raw.length ≤ l.scalars.bytes) (wrong : raw.length ≠ 8 * mask.count true) :
    ∃ a, FlatColumn.pageParameters layout 6 f.value = some a ∧
      decode z leaf a l (FlatColumn.frameBody s f) =
        .error (.scalar (if raw.length < 8 * mask.count true then .truncated else .trailingBytes)) :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.Zstd.wrong_extent physical arity parts width values bytes wrong

/-- Lowering either body limit alone below its own declared size fails before expansion. -/
theorem short_caps (physical : leaf.physicalType = some .int64)
    (arity : leaf.numChildren.getD 0 = 0) (w : FrameSlots z l layout s f xs) (cap : Nat) :
    ∃ a, FlatColumn.pageParameters layout 6 f.value = some a ∧
      (cap < f.value.compressedSize →
        decode z leaf a { l with page.compressedBytes := cap }
          (FlatColumn.frameBody s f) = .error (.page (.scalar (.payload .compressedLimit)))) ∧
      (cap < f.value.uncompressedSize →
        decode z leaf a { l with page.uncompressedBytes := cap }
          (FlatColumn.frameBody s f) = .error (.page (.scalar (.payload .outputLimit)))) :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.Zstd.short_caps physical arity w cap

/-- The Compact header at the original cursor and its body read back together. -/
theorem readPage_wire {framing : Page.Limits} {span : Footer.Span} {cursor : Nat}
    (physical : leaf.physicalType = some .int64) (arity : leaf.numChildren.getD 0 = 0)
    (inSource : span.stop ≤ s.length) (framed : Page.HeaderWire.WireFrame framing s span cursor f)
    (slots : FrameSlots z l layout s f xs) :
    Page.readPage framing s span cursor = .ok f ∧ xs.length = FlatColumn.pageSlots f.value ∧
    ∃ a, FlatColumn.pageParameters layout 6 f.value = some a ∧
      decode z leaf a l (FlatColumn.frameBody s f) = .ok xs :=
  ⟨Page.HeaderWire.readPage_wire inSource framed, decode_wire physical arity slots⟩

variable {span : Footer.Span} {fs : List Page.Frame} {pages : List (List (Option Int64))}

/-- The original frames cover the span exactly and decode in order. The caller
supplies the leaf and layout. This theorem does not bind a footer ordinal. -/
theorem readChunk_wire {framing : Page.Limits}
    (physical : leaf.physicalType = some .int64) (arity : leaf.numChildren.getD 0 = 0)
    (framed : Page.HeaderWire.ChunkFrames framing s span fs)
    (slots : List.Forall₂ (FrameSlots z l layout s) fs pages) :
    Page.readChunk framing s span = .ok fs ∧ Page.Chain span span.start span.stop fs ∧
    (fs.map (FlatColumn.pageSlots ∘ Page.Frame.value)).sum = pages.flatten.length ∧
    List.Forall₂ (fun f xs => ∃ a, FlatColumn.pageParameters layout 6 f.value = some a ∧
      decode z leaf a l (FlatColumn.frameBody s f) = .ok xs) fs pages :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.Zstd.readChunk_wire physical arity framed slots

end Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Zstd
