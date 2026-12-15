module

public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Float.Defs
import Silmaril.Proofs.Formats.Parquet.ByteStreamSplitPage.V2Float.Page
import Silmaril.Proofs.Formats.Parquet.ByteStreamSplitPage.V2Float.Column

public section

namespace Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Float

open MixedBooleanFloat (floatPolicy decodeFloat)

variable {layout : FlatColumn.Layout} {s : Bytes} {f : Page.Frame}

/-- Byte j of present word i is at offset j × N + i in the exact value suffix. -/
theorem lanes_wire (ws : List UInt32) :
    (lanes ws).length = 4 * ws.length ∧
      ByteStreamSplit.LaneOrder 4 ws.length (.ofList (lanes ws)) (ws.map Plain.writeUInt32Word) :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Float.lanes_wire ws

/-- Transposition recovers every original bit pattern, without floating-point arithmetic. -/
theorem decode_lanes {l : ByteStreamSplit.Limits} (ws : List UInt32)
    (width : 4 ≤ l.width) (small : ws.length < 2^31)
    (values : ws.length ≤ l.values) (bytes : 4 * ws.length ≤ l.bytes) :
    ByteStreamSplit.decode .floatBits l ws.length (.ofList (lanes ws)) = .ok ws :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Float.decode_lanes ws width small values bytes

/-- Only the suffix after the raw definition bytes goes to the scalar decoder. -/
theorem prepared {l : ScalarPage.Limits} {mask : List Bool} {raw : List UInt8}
    (w : Sections l layout s f mask raw) :
    ∃ a, FlatColumn.pageParameters layout 0 f.value = some a ∧ a.encoding = 9 ∧
      ScalarPage.prepareFor 9 a l (FlatColumn.frameBody s f) = .ok ⟨mask, .ofList raw⟩ :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Float.prepared w

variable {l : Limits} {xs : List (Option UInt32)} {leaf : Footer.SchemaElement}

/-- The lane length excludes nulls. Required pages contain no definitions or nulls. -/
theorem FrameSlots.extent (w : FrameSlots l layout s f xs) :
    ∃ h : Page.DataV2, f.value.kind = .dataV2 h ∧
      (xs.filterMap id).length = h.numValues - h.numNulls ∧
      f.value.uncompressedSize = f.value.compressedSize ∧
      f.value.compressedSize = h.definitionBytes + 4 * (h.numValues - h.numNulls) ∧
      (FlatColumn.frameBody s f).toList.drop h.definitionBytes = lanes (xs.filterMap id) ∧
      (layout = .required → h.definitionBytes = 0 ∧ h.numNulls = 0) :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Float.extent w

/-- The existing page decoder returns exactly the witnessed raw-word slots. -/
theorem decode_wire (physical : leaf.physicalType = some .float)
    (arity : leaf.numChildren.getD 0 = 0) (w : FrameSlots l layout s f xs) :
    xs.length = FlatColumn.pageSlots f.value ∧
    ∃ a, FlatColumn.pageParameters layout 0 f.value = some a ∧
      ByteStreamSplitPage.decode leaf .float a l (FlatColumn.frameBody s f) = .ok ⟨.floatBits, xs⟩ :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Float.decode_wire physical arity w

/-- Within the other bounds, a short suffix or even one extra byte fails. -/
theorem wrong_extent {mask : List Bool} {raw : List UInt8}
    (physical : leaf.physicalType = some .float) (arity : leaf.numChildren.getD 0 = 0)
    (parts : Sections l.page layout s f mask raw)
    (width : 4 ≤ l.scalars.width) (values : mask.count true ≤ l.scalars.values)
    (bytes : raw.length ≤ l.scalars.bytes) (wrong : raw.length ≠ 4 * mask.count true) :
    ∃ a, FlatColumn.pageParameters layout 0 f.value = some a ∧
      ByteStreamSplitPage.decode leaf .float a l (FlatColumn.frameBody s f) =
        .error (.scalar (if raw.length < 4 * mask.count true then .truncated else .trailingBytes)) :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Float.wrong_extent physical arity parts width values bytes wrong

/-- The original mask and lanes determine the ordered raw words uniquely. -/
theorem FrameSlots.unique {ys : List (Option UInt32)}
    (left : FrameSlots l layout s f xs) (right : FrameSlots l layout s f ys) : xs = ys :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Float.unique left right

variable {col : FlatColumn.Limits} {span : Footer.Span} {fs : List Page.Frame}
  {pages : List (List (Option UInt32))}

/-- The original Compact frames and their page-local lanes read in order. -/
theorem readChunk_wire {framing : Page.Limits} {leaf : Footer.SchemaElement}
    (physical : leaf.physicalType = some .float) (arity : leaf.numChildren.getD 0 = 0)
    (framed : Page.HeaderWire.ChunkFrames framing s span fs)
    (slots : List.Forall₂ (FrameSlots l layout s) fs pages) :
    Page.readChunk framing s span = .ok fs ∧
    (fs.map (FlatColumn.pageSlots ∘ Page.Frame.value)).sum = pages.flatten.length ∧
    List.Forall₂ (fun f xs => ∃ a, FlatColumn.pageParameters layout 0 f.value = some a ∧
      ByteStreamSplitPage.decode leaf .float a l (FlatColumn.frameBody s f) = .ok ⟨.floatBits, xs⟩) fs pages :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Float.readChunk_wire physical arity framed slots

/-- At a checked optional FLOAT ordinal the existing callback and flat reader
accept every page. Snapshot opening and file layout are separate. -/
theorem column {sn : Snapshot.Checked} {name : String}
    (b : FlatColumn.Binding sn ⟨name, .float, .optional⟩) {j : Nat} {g : Footer.RowGroup} {c : Footer.ColumnChunk}
    (arity : b.leaf.numChildren.getD 0 = 0)
    (atGroup : sn.groupAt j = some g) (atColumn : g.columns[b.columnOrdinal]? = some c)
    (path : c.metadata.pathInSchema = [name]) (physical : c.metadata.physicalType = .float)
    (bounds : Footer.ColumnBounds sn.footer.start c)
    (w : Chunk col sn.bytes g c.metadata xs) :
    FlatColumn.readColumn b col floatPolicy (decodeFloat col) j = .ok xs ∧
      FlatColumn.ColumnWireWith .uncompressed b col (fun _ => FrameSlots (pageLimits col) .optional) j g xs :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Float.column b arity atGroup atColumn path physical bounds w

end Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Float
