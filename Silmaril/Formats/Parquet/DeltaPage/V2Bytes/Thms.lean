module

public import Silmaril.Formats.Parquet.DeltaPage.V2Bytes.Defs
public import Silmaril.Formats.Parquet.DeltaByteArray.Wire.Thms
import Silmaril.Proofs.Formats.Parquet.DeltaPage.V2Bytes.Page
import Silmaril.Proofs.Formats.Parquet.DeltaPage.V2Bytes.Column

public section

namespace Silmaril.Formats.Parquet.DeltaPage.V2Bytes

variable {l : DeltaPage.Limits} {layout : FlatColumn.Layout}
  {s : Bytes} {f : Page.Frame} {xs : List (Option Bytes)}
  {span : Footer.Span} {fs : List Page.Frame} {pages : List (List (Option Bytes))}

/-- The selected encoding sees the exact raw suffix after the definition bytes. -/
theorem prepared {l : ScalarPage.Limits} {mask : List Bool} {raw : List UInt8}
    (w : Sections l layout s f mask raw) :
    ∃ a, FlatColumn.pageParameters layout 0 f.value = some a ∧ a.encoding = 7 ∧
      ScalarPage.prepareFor 7 a l (FlatColumn.frameBody s f) = .ok ⟨mask, .ofList raw⟩ :=
  Proofs.Formats.Parquet.DeltaPage.V2Bytes.prepared w

/-- Reconstruct the complete nullable page with the actual tag-7 decoder. -/
theorem decode_wire (w : FrameSlots l layout s f xs) :
    xs.length = FlatColumn.pageSlots f.value ∧
    ∃ a, FlatColumn.pageParameters layout 0 f.value = some a ∧
      DeltaPage.decode .byteArray a l (FlatColumn.frameBody s f) = .ok xs :=
  Proofs.Formats.Parquet.DeltaPage.V2Bytes.decode_wire w

/-- Fixed physical type, limits and original frame determine every slot. -/
theorem FrameSlots.unique {ys : List (Option Bytes)}
    (left : FrameSlots l layout s f xs) (right : FrameSlots l layout s f ys) : xs = ys := by
  obtain ⟨_, a, ha, da⟩ := decode_wire left
  obtain ⟨_, b, hb, db⟩ := decode_wire right
  cases Option.some.inj (ha.symm.trans hb); exact Except.ok.inj (da.symm.trans db)

/-- The Compact chain reads back in order. Each original header selects
parameters under which its own payload decodes to the corresponding slots. -/
theorem readChunk_wire {framing : Page.Limits}
    (framed : Page.HeaderWire.ChunkFrames framing s span fs)
    (slots : List.Forall₂ (FrameSlots l layout s) fs pages) :
    Page.readChunk framing s span = .ok fs ∧
    (fs.map (FlatColumn.pageSlots ∘ Page.Frame.value)).sum = pages.flatten.length ∧
    List.Forall₂ (fun f xs => ∃ a, FlatColumn.pageParameters layout 0 f.value = some a ∧
      DeltaPage.decode .byteArray a l (FlatColumn.frameBody s f) = .ok xs) fs pages :=
  Proofs.Formats.Parquet.DeltaPage.V2Bytes.readChunk_wire framed slots

/-- At the original group and leaf ordinal, local metadata, bounds and the
independent frame chain suffice for the uncompressed reader and the shared
column relation. Snapshot opening and layout remain separate. -/
theorem column {col : FlatColumn.Limits} {sn : Snapshot.Checked} {name : String}
    (b : FlatColumn.Binding sn ⟨name, .byteArray, layout⟩) {j : Nat} {g : Footer.RowGroup} {c : Footer.ColumnChunk}
    (atGroup : sn.groupAt j = some g) (atColumn : g.columns[b.columnOrdinal]? = some c)
    (path : c.metadata.pathInSchema = [name]) (physical : c.metadata.physicalType = .byteArray)
    (bounds : Footer.ColumnBounds sn.footer.start c)
    (w : Chunk col l sn.bytes layout g c.metadata xs) :
    FlatColumn.readColumn b col policy (decodePage l layout) j = .ok xs ∧
      FlatColumn.ColumnWireWith .uncompressed b col (fun _ => FrameSlots l layout) j g xs :=
  Proofs.Formats.Parquet.DeltaPage.V2Bytes.column b atGroup atColumn path physical bounds w

end Silmaril.Formats.Parquet.DeltaPage.V2Bytes
