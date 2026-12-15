module

public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Defs
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms
import Silmaril.Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.Page

public section

namespace Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64

/-- Each original octet occupies its prescribed lane in the unpadded suffix. -/
theorem Lanes.wire {raw : List UInt8} {ws : List Int64} (h : Lanes raw ws) :
    raw.length = 8 * ws.length ∧
      ByteStreamSplit.LaneOrder 8 ws.length (.ofList raw) (ws.map fun w => Plain.writeUInt64Word w.toUInt64) := by
  simpa only [List.length_map, List.map_map, Function.comp_def] using And.intro h.extent h.order

/-- Integer bit reinterpretation preserves the full signed range. -/
theorem bits_roundtrip (v : Int64) : v.toUInt64.toInt64 = v := rfl

/-- The scalar arms share transposition and all extent errors. Only the
interpretation of the unsigned word changes. No floating value is evaluated. -/
theorem decode_signed (l : ByteStreamSplit.Limits) (n : Nat) (s : Bytes) :
    ByteStreamSplit.decode .int64 l n s =
      (ByteStreamSplit.decode .doubleBits l n s).map (List.map UInt64.toInt64) :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.decode_signed l n s

/-- Every little-endian word survives transposition bit for bit. -/
theorem decode_lanes {l : ByteStreamSplit.Limits} {raw : List UInt8} {ws : List Int64}
    (lanes : Lanes raw ws) (width : 8 ≤ l.width) (small : ws.length < 2^31)
    (values : ws.length ≤ l.values) (bytes : 8 * ws.length ≤ l.bytes) :
    ByteStreamSplit.decode .int64 l ws.length (.ofList raw) = .ok ws :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.decode_lanes lanes width small values bytes

variable {layout : FlatColumn.Layout} {s : Bytes} {f : Page.Frame}
  {l : Limits} {xs : List (Option Int64)} {leaf : Footer.SchemaElement}

/-- The stored body consists of raw definitions and exactly eight bytes per present slot. -/
theorem FrameSlots.extent (w : FrameSlots l layout s f xs) :
    ∃ h : Page.DataV2, f.value.kind = .dataV2 h ∧
      h.encoding = 9 ∧ h.repetitionBytes = 0 ∧ h.numRows = xs.length ∧ h.numValues = xs.length ∧
      h.numNulls = (xs.map Option.isSome).count false ∧
      (xs.filterMap id).length = h.numValues - h.numNulls ∧
      f.value.uncompressedSize = f.value.compressedSize ∧
      f.value.compressedSize = h.definitionBytes + 8 * (h.numValues - h.numNulls) ∧
      Lanes ((FlatColumn.frameBody s f).toList.drop h.definitionBytes) (xs.filterMap id) ∧
      (layout = .required → h.definitionBytes = 0 ∧ h.numNulls = 0) :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.extent w

/-- Page preparation and reconstruction recover the original mask and all 64 bits. -/
theorem decode_wire (physical : leaf.physicalType = some .int64)
    (arity : leaf.numChildren.getD 0 = 0) (w : FrameSlots l layout s f xs) :
    xs.length = FlatColumn.pageSlots f.value ∧
    ∃ a, FlatColumn.pageParameters layout 0 f.value = some a ∧
      ByteStreamSplitPage.decode leaf .int64 a l (FlatColumn.frameBody s f) = .ok ⟨.int64, xs⟩ :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.decode_wire physical arity w

/-- The Compact header at the original cursor and its body read back together. -/
theorem readPage_wire {framing : Page.Limits} {span : Footer.Span} {cursor : Nat}
    (physical : leaf.physicalType = some .int64) (arity : leaf.numChildren.getD 0 = 0)
    (inSource : span.stop ≤ s.length) (framed : Page.HeaderWire.WireFrame framing s span cursor f)
    (slots : FrameSlots l layout s f xs) :
    Page.readPage framing s span cursor = .ok f ∧ xs.length = FlatColumn.pageSlots f.value ∧
    ∃ a, FlatColumn.pageParameters layout 0 f.value = some a ∧
      ByteStreamSplitPage.decode leaf .int64 a l (FlatColumn.frameBody s f) = .ok ⟨.int64, xs⟩ :=
  ⟨Page.HeaderWire.readPage_wire inSource framed, decode_wire physical arity slots⟩

/-- Within the other bounds the scalar decoder rejects short and padded suffixes. -/
theorem wrong_extent {mask : List Bool} {raw : List UInt8}
    (physical : leaf.physicalType = some .int64) (arity : leaf.numChildren.getD 0 = 0)
    (parts : V2Float.Sections l.page layout s f mask raw)
    (width : 8 ≤ l.scalars.width) (values : mask.count true ≤ l.scalars.values)
    (bytes : raw.length ≤ l.scalars.bytes) (wrong : raw.length ≠ 8 * mask.count true) :
    ∃ a, FlatColumn.pageParameters layout 0 f.value = some a ∧
      ByteStreamSplitPage.decode leaf .int64 a l (FlatColumn.frameBody s f) =
        .error (.scalar (if raw.length < 8 * mask.count true then .truncated else .trailingBytes)) :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.wrong_extent physical arity parts width values bytes wrong

/-- The same frame, layout and original bytes determine a unique sequence of slots. -/
theorem FrameSlots.unique {ys : List (Option Int64)}
    (left : FrameSlots l layout s f xs) (right : FrameSlots l layout s f ys) : xs = ys :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.unique left right

/-- Reducing only the scalar byte cap below the lane extent fails before transposition. -/
theorem short_bytes (physical : leaf.physicalType = some .int64)
    (arity : leaf.numChildren.getD 0 = 0) (w : FrameSlots l layout s f xs)
    {cap : Nat} (short : cap < 8 * (xs.filterMap id).length) :
    ∃ a, FlatColumn.pageParameters layout 0 f.value = some a ∧
      ByteStreamSplitPage.decode leaf .int64 a { l with scalars.bytes := cap } (FlatColumn.frameBody s f) =
        .error (.scalar .byteLimit) :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.short_bytes physical arity w short

variable {span : Footer.Span} {fs : List Page.Frame} {pages : List (List (Option Int64))}

/-- The original frames cover the span exactly and decode in order. The caller
supplies the leaf and layout. This theorem does not bind a footer ordinal. -/
theorem readChunk_wire {framing : Page.Limits}
    (physical : leaf.physicalType = some .int64) (arity : leaf.numChildren.getD 0 = 0)
    (framed : Page.HeaderWire.ChunkFrames framing s span fs)
    (slots : List.Forall₂ (FrameSlots l layout s) fs pages) :
    Page.readChunk framing s span = .ok fs ∧ Page.Chain span span.start span.stop fs ∧
    (fs.map (FlatColumn.pageSlots ∘ Page.Frame.value)).sum = pages.flatten.length ∧
    List.Forall₂ (fun f xs => ∃ a, FlatColumn.pageParameters layout 0 f.value = some a ∧
      ByteStreamSplitPage.decode leaf .int64 a l (FlatColumn.frameBody s f) = .ok ⟨.int64, xs⟩) fs pages :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.readChunk_wire physical arity framed slots

end Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64
