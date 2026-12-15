module

public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Fixed.Defs
import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Float.Thms
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms
import Silmaril.Proofs.Formats.Parquet.ByteStreamSplitPage.V2Fixed.Page

public section

namespace Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Fixed

open V2Float (Sections)
variable {width : Nat} {leaf : Footer.SchemaElement} {layout : FlatColumn.Layout}

/-- The native selector uses the exact byte length declared by this leaf. -/
theorem Leaf.select (h : Leaf leaf layout width) :
    ByteStreamSplitPage.selectKind leaf .fixedLenByteArray = .ok (.fixedLenBytes width) :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Fixed.select h

/-- A missing, nonpositive or out-of-i32 width fails before page preparation. -/
theorem invalid_width (physical : leaf.physicalType = some .fixedLenByteArray)
    (arity : leaf.numChildren.getD 0 = 0)
    (invalid : ∀ n, leaf.typeLength = some n → n ≤ 0 ∨ (ByteStreamSplit.signedSizeLimit : Int) ≤ n)
    (a : ScalarPage.Parameters) (l : ByteStreamSplitPage.Limits) (body : Bytes) :
    ByteStreamSplitPage.decode leaf .fixedLenByteArray a l body = .error .invalidFixedWidth :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Fixed.invalid_width physical arity invalid a l body

/-- The independent cell indices give the shared transposition relation. -/
theorem Lanes.order {raw : List UInt8} {cells : List Bytes} (h : Lanes width raw cells) :
    ByteStreamSplit.LaneOrder width cells.length (.ofList raw) (cells.map Bytes.toList) :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Fixed.laneOrder h

/-- Recover opaque cells directly in their original byte order. -/
theorem decode_lanes {l : ByteStreamSplit.Limits} {raw : List UInt8} {cells : List Bytes}
    (lanes : Lanes width raw cells) (positive : 0 < width) (bounded : width < ByteStreamSplit.signedSizeLimit)
    (cap : width ≤ l.width) (small : cells.length < 2^31)
    (values : cells.length ≤ l.values) (bytes : width * cells.length ≤ l.bytes) :
    ByteStreamSplit.decode (.fixedLenBytes width) l cells.length (.ofList raw) = .ok cells :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Fixed.decode_lanes lanes positive bounded cap small values bytes

variable {s : Bytes} {f : Page.Frame} {l : Limits} {xs : List (Option Bytes)}

/-- Only present cells occupy lanes. Required pages have no definitions or nulls. -/
theorem FrameSlots.extent (w : FrameSlots width l layout s f xs) :
    ∃ h : Page.DataV2, f.value.kind = .dataV2 h ∧
      h.encoding = 9 ∧ h.repetitionBytes = 0 ∧ h.numRows = xs.length ∧ h.numValues = xs.length ∧
      h.numNulls = (xs.map Option.isSome).count false ∧
      (xs.filterMap id).length = h.numValues - h.numNulls ∧
      f.value.uncompressedSize = f.value.compressedSize ∧
      f.value.compressedSize = h.definitionBytes + width * (h.numValues - h.numNulls) ∧
      Lanes width ((FlatColumn.frameBody s f).toList.drop h.definitionBytes) (xs.filterMap id) ∧
      (layout = .required → h.definitionBytes = 0 ∧ h.numNulls = 0) :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Fixed.extent w

/-- The checked decoder reconstructs every opaque cell and null slot. -/
theorem decode_wire (field : Leaf leaf layout width)
    (w : FrameSlots width l layout s f xs) :
    xs.length = FlatColumn.pageSlots f.value ∧
    ∃ a, FlatColumn.pageParameters layout 0 f.value = some a ∧
      ByteStreamSplitPage.decode leaf .fixedLenByteArray a l (FlatColumn.frameBody s f) =
        .ok ⟨.fixedLenBytes width, xs⟩ :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Fixed.decode_wire field w

/-- This width holds in the nullable slot sequence before removing nulls. -/
theorem FrameSlots.cell_width (w : FrameSlots width l layout s f xs) {c : Bytes} (hc : some c ∈ xs) :
    c.length = width :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Fixed.cell_width w hc

/-- The checked leaf and original frame determine all opaque cells and null positions. -/
theorem FrameSlots.unique {ys : List (Option Bytes)} (field : Leaf leaf layout width)
    (left : FrameSlots width l layout s f xs) (right : FrameSlots width l layout s f ys) : xs = ys :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Fixed.unique field left right

/-- Read at the original Compact cursor and recover the independently witnessed slots. -/
theorem readPage_wire {framing : Page.Limits} {span : Footer.Span} {cursor : Nat}
    (field : Leaf leaf layout width)
    (inSource : span.stop ≤ s.length) (framed : Page.HeaderWire.WireFrame framing s span cursor f)
    (slots : FrameSlots width l layout s f xs) :
    Page.readPage framing s span cursor = .ok f ∧ xs.length = FlatColumn.pageSlots f.value ∧
    ∃ a, FlatColumn.pageParameters layout 0 f.value = some a ∧
      ByteStreamSplitPage.decode leaf .fixedLenByteArray a l (FlatColumn.frameBody s f) =
        .ok ⟨.fixedLenBytes width, xs⟩ :=
  ⟨Page.HeaderWire.readPage_wire inSource framed, decode_wire field slots⟩

/-- Within the other bounds, short and padded suffixes give distinct errors. -/
theorem wrong_extent {mask : List Bool} {raw : List UInt8}
    (field : Leaf leaf layout width)
    (parts : Sections l.page layout s f mask raw)
    (cap : width ≤ l.scalars.width) (values : mask.count true ≤ l.scalars.values)
    (bytes : raw.length ≤ l.scalars.bytes) (wrong : raw.length ≠ width * mask.count true) :
    ∃ a, FlatColumn.pageParameters layout 0 f.value = some a ∧
      ByteStreamSplitPage.decode leaf .fixedLenByteArray a l (FlatColumn.frameBody s f) =
        .error (.scalar (if raw.length < width * mask.count true then .truncated else .trailingBytes)) :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Fixed.wrong_extent field parts cap values bytes wrong

/-- The scalar width cap applies even to all-null or zero-slot pages. -/
theorem width_limit {mask : List Bool} {raw : List UInt8}
    (field : Leaf leaf layout width) (parts : Sections l.page layout s f mask raw)
    (short : l.scalars.width < width) :
    ∃ a, FlatColumn.pageParameters layout 0 f.value = some a ∧
      ByteStreamSplitPage.decode leaf .fixedLenByteArray a l (FlatColumn.frameBody s f) =
        .error (.scalar .widthLimit) :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Fixed.width_limit field parts short

/-- Reducing the scalar byte cap below the exact lane extent fails before transposition. -/
theorem short_bytes (field : Leaf leaf layout width)
    (w : FrameSlots width l layout s f xs)
    {cap : Nat} (short : cap < width * (xs.filterMap id).length) :
    ∃ a, FlatColumn.pageParameters layout 0 f.value = some a ∧
      ByteStreamSplitPage.decode leaf .fixedLenByteArray a { l with scalars.bytes := cap } (FlatColumn.frameBody s f) =
        .error (.scalar .byteLimit) :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Fixed.short_bytes field w short

variable {span : Footer.Span} {fs : List Page.Frame} {pages : List (List (Option Bytes))}

/-- One matched leaf applies to every page. Read the entire original span
in order, restarting lanes at each frame. Footer binding is separate. -/
theorem readChunk_wire {framing : Page.Limits}
    (field : Leaf leaf layout width)
    (framed : Page.HeaderWire.ChunkFrames framing s span fs)
    (slots : List.Forall₂ (FrameSlots width l layout s) fs pages) :
    Page.readChunk framing s span = .ok fs ∧ Page.Chain span span.start span.stop fs ∧
    (fs.map (FlatColumn.pageSlots ∘ Page.Frame.value)).sum = pages.flatten.length ∧
    List.Forall₂ (fun f xs => ∃ a, FlatColumn.pageParameters layout 0 f.value = some a ∧
      ByteStreamSplitPage.decode leaf .fixedLenByteArray a l (FlatColumn.frameBody s f) =
        .ok ⟨.fixedLenBytes width, xs⟩) fs pages :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Fixed.readChunk_wire field framed slots

end Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Fixed
