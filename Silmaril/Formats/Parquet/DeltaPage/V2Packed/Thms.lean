module

public import Silmaril.Formats.Parquet.DeltaPage.V2Packed.Defs
import Silmaril.Proofs.Formats.Parquet.DeltaPage.V2Packed.Page
import Silmaril.Proofs.Formats.Parquet.DeltaPage.V2Packed.Chunk

public section

namespace Silmaril.Formats.Parquet.DeltaPage.V2Packed

variable {p : DeltaBinaryPacked.Physical} {l : DeltaPage.Limits} {layout : FlatColumn.Layout}
  {s : Bytes} {f : Page.Frame} {xs : List (Option p.Value)}
  {span : Footer.Span} {fs : List Page.Frame} {pages : List (List (Option p.Value))}

/-- The selected encoding sees the exact raw suffix after the definition bytes. -/
theorem prepared {l : ScalarPage.Limits} {mask : List Bool} {raw : List UInt8}
    (w : Sections l layout s f mask raw) :
    ∃ a, FlatColumn.pageParameters layout 0 f.value = some a ∧ a.encoding = 5 ∧
      ScalarPage.prepareFor 5 a l (FlatColumn.frameBody s f) = .ok ⟨mask, .ofList raw⟩ :=
  Proofs.Formats.Parquet.DeltaPage.V2Packed.prepared w

/-- Reconstruct the complete nullable page with the actual tag-5 decoder. -/
theorem decode_wire (w : FrameSlots p l layout s f xs) :
    xs.length = FlatColumn.pageSlots f.value ∧
    ∃ a, FlatColumn.pageParameters layout 0 f.value = some a ∧
      DeltaPage.decode (.signed p) a l (FlatColumn.frameBody s f) = .ok xs :=
  Proofs.Formats.Parquet.DeltaPage.V2Packed.decode_wire w

/-- Fixed physical type, limits and original frame determine every slot. -/
theorem FrameSlots.unique {ys : List (Option p.Value)}
    (left : FrameSlots p l layout s f xs) (right : FrameSlots p l layout s f ys) : xs = ys := by
  obtain ⟨_, a, ha, da⟩ := decode_wire left
  obtain ⟨_, b, hb, db⟩ := decode_wire right
  cases Option.some.inj (ha.symm.trans hb); exact Except.ok.inj (da.symm.trans db)

/-- The Compact chain reads back in order. Each original header selects
parameters under which its own payload decodes to the corresponding slots. -/
theorem readChunk_wire {framing : Page.Limits}
    (framed : Page.HeaderWire.ChunkFrames framing s span fs)
    (slots : List.Forall₂ (FrameSlots p l layout s) fs pages) :
    Page.readChunk framing s span = .ok fs ∧
    (fs.map (FlatColumn.pageSlots ∘ Page.Frame.value)).sum = pages.flatten.length ∧
    List.Forall₂ (fun f xs => ∃ a, FlatColumn.pageParameters layout 0 f.value = some a ∧
      DeltaPage.decode (.signed p) a l (FlatColumn.frameBody s f) = .ok xs) fs pages :=
  Proofs.Formats.Parquet.DeltaPage.V2Packed.readChunk_wire framed slots

/-- At an associated footer ordinal these pages supply the shared column
relation. Column policy, file opening and layout remain separate. -/
theorem columnWire {snapshot : Snapshot.Checked} {name : String} {index : Nat} {limits : FlatColumn.Limits}
    (b : FlatColumn.Binding snapshot ⟨name, (DeltaPage.Kind.signed p).physicalType, layout⟩)
    {g : Footer.RowGroup} {c : Footer.ColumnChunk}
    (group : snapshot.groupAt index = some g) (column : g.columns[b.columnOrdinal]? = some c)
    (path : c.metadata.pathInSchema = [b.leaf.name])
    (physical : c.metadata.physicalType = (DeltaPage.Kind.signed p).physicalType)
    (count : c.metadata.numValues = g.numRows) (codec : c.metadata.codec = 0)
    (extent : Page.columnSpan snapshot.footer.start c.metadata = some span)
    (framed : Page.HeaderWire.ChunkFrames limits.framing snapshot.bytes span fs)
    (slots : List.Forall₂ (FrameSlots p l layout snapshot.bytes) fs pages)
    (rows : pages.flatten.length = g.numRows.toNat) :
    FlatColumn.ColumnWireWith .uncompressed b limits (fun _ => FrameSlots p l layout)
      index g pages.flatten :=
  Proofs.Formats.Parquet.DeltaPage.V2Packed.columnWire b group column path physical count codec extent framed slots rows

end Silmaril.Formats.Parquet.DeltaPage.V2Packed
