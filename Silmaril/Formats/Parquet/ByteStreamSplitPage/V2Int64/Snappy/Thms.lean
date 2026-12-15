module

public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Snappy.Defs
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms
import Silmaril.Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.Snappy.Page

public section

namespace Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Snappy

variable {layout : FlatColumn.Layout} {s : Bytes} {f : Page.Frame}

/-- The native preparation step returns the raw mask and exactly the expanded suffix. -/
theorem prepared {l : ScalarPage.Limits} {mask : List Bool} {raw : List UInt8}
    (w : Sections l layout s f mask raw) :
    ∃ a, FlatColumn.pageParameters layout 1 f.value = some a ∧ a.encoding = 9 ∧
      ScalarPage.prepareFor 9 a l (FlatColumn.frameBody s f) = .ok ⟨mask, .ofList raw⟩ :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.Snappy.prepared w

variable {l : Limits} {xs : List (Option Int64)} {leaf : Footer.SchemaElement}

/-- Both sizes count the raw levels once. Only present words occupy expanded lanes. -/
theorem FrameSlots.extent (w : FrameSlots l layout s f xs) :
    ∃ (h : Page.DataV2) (encoded raw : List UInt8), f.value.kind = .dataV2 h ∧
      h.encoding = 9 ∧ h.repetitionBytes = 0 ∧ h.numRows = xs.length ∧ h.numValues = xs.length ∧
      h.numNulls = (xs.map Option.isSome).count false ∧
      (xs.filterMap id).length = h.numValues - h.numNulls ∧
      f.value.compressedSize = h.definitionBytes + encoded.length ∧
      f.value.uncompressedSize = h.definitionBytes + 8 * (h.numValues - h.numNulls) ∧
      (FlatColumn.frameBody s f).toList.drop h.definitionBytes = encoded ∧
      PageBody.Expands (if h.isCompressed then .snappy else .uncompressed) encoded raw ∧
      Lanes raw (xs.filterMap id) ∧
      (layout = .required → h.definitionBytes = 0 ∧ h.numNulls = 0) :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.Snappy.extent w

/-- A codec-0 witness transfers unchanged when the original V2 flag is false. -/
theorem of_raw (w : ByteStreamSplitPage.V2Int64.FrameSlots l layout s f xs)
    {h : Page.DataV2} (v2 : f.value.kind = .dataV2 h) (flag : h.isCompressed = false) :
    FrameSlots l layout s f xs :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.Snappy.of_raw w v2 flag

/-- Slot reconstruction preserves null positions and the signed interpretation of all 64 bits. -/
theorem decode_wire (physical : leaf.physicalType = some .int64)
    (arity : leaf.numChildren.getD 0 = 0) (w : FrameSlots l layout s f xs) :
    xs.length = FlatColumn.pageSlots f.value ∧
    ∃ a, FlatColumn.pageParameters layout 1 f.value = some a ∧
      ByteStreamSplitPage.decode leaf .int64 a l (FlatColumn.frameBody s f) = .ok ⟨.int64, xs⟩ :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.Snappy.decode_wire physical arity w

/-- A valid expansion with too few or too many lane bytes fails the exact scalar extent check. -/
theorem wrong_extent {mask : List Bool} {raw : List UInt8}
    (physical : leaf.physicalType = some .int64) (arity : leaf.numChildren.getD 0 = 0)
    (parts : Sections l.page layout s f mask raw)
    (width : 8 ≤ l.scalars.width) (values : mask.count true ≤ l.scalars.values)
    (bytes : raw.length ≤ l.scalars.bytes) (wrong : raw.length ≠ 8 * mask.count true) :
    ∃ a, FlatColumn.pageParameters layout 1 f.value = some a ∧
      ByteStreamSplitPage.decode leaf .int64 a l (FlatColumn.frameBody s f) =
        .error (.scalar (if raw.length < 8 * mask.count true then .truncated else .trailingBytes)) :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.Snappy.wrong_extent physical arity parts width values bytes wrong

/-- Lowering either body limit alone below its own declared size fails before expansion. -/
theorem short_caps (physical : leaf.physicalType = some .int64)
    (arity : leaf.numChildren.getD 0 = 0) (w : FrameSlots l layout s f xs) (cap : Nat) :
    ∃ a, FlatColumn.pageParameters layout 1 f.value = some a ∧
      (cap < f.value.compressedSize →
        ByteStreamSplitPage.decode leaf .int64 a { l with page.compressedBytes := cap }
          (FlatColumn.frameBody s f) = .error (.page (.payload .compressedLimit))) ∧
      (cap < f.value.uncompressedSize →
        ByteStreamSplitPage.decode leaf .int64 a { l with page.uncompressedBytes := cap }
          (FlatColumn.frameBody s f) = .error (.page (.payload .outputLimit))) :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.Snappy.short_caps physical arity w cap

/-- The Compact header at the original cursor and its body read back together. -/
theorem readPage_wire {framing : Page.Limits} {span : Footer.Span} {cursor : Nat}
    (physical : leaf.physicalType = some .int64) (arity : leaf.numChildren.getD 0 = 0)
    (inSource : span.stop ≤ s.length) (framed : Page.HeaderWire.WireFrame framing s span cursor f)
    (slots : FrameSlots l layout s f xs) :
    Page.readPage framing s span cursor = .ok f ∧ xs.length = FlatColumn.pageSlots f.value ∧
    ∃ a, FlatColumn.pageParameters layout 1 f.value = some a ∧
      ByteStreamSplitPage.decode leaf .int64 a l (FlatColumn.frameBody s f) = .ok ⟨.int64, xs⟩ :=
  ⟨Page.HeaderWire.readPage_wire inSource framed, decode_wire physical arity slots⟩

variable {span : Footer.Span} {fs : List Page.Frame} {pages : List (List (Option Int64))}

/-- The original frames cover the span exactly and decode in order. The caller
supplies the leaf and layout. This theorem does not bind a footer ordinal. -/
theorem readChunk_wire {framing : Page.Limits}
    (physical : leaf.physicalType = some .int64) (arity : leaf.numChildren.getD 0 = 0)
    (framed : Page.HeaderWire.ChunkFrames framing s span fs)
    (slots : List.Forall₂ (FrameSlots l layout s) fs pages) :
    Page.readChunk framing s span = .ok fs ∧ Page.Chain span span.start span.stop fs ∧
    (fs.map (FlatColumn.pageSlots ∘ Page.Frame.value)).sum = pages.flatten.length ∧
    List.Forall₂ (fun f xs => ∃ a, FlatColumn.pageParameters layout 1 f.value = some a ∧
      ByteStreamSplitPage.decode leaf .int64 a l (FlatColumn.frameBody s f) = .ok ⟨.int64, xs⟩) fs pages :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.Snappy.readChunk_wire physical arity framed slots

end Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Snappy
