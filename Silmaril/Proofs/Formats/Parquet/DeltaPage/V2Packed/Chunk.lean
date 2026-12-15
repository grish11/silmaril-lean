module

public import Silmaril.Formats.Parquet.DeltaPage.V2Packed.Defs
import Silmaril.Proofs.Formats.Parquet.DeltaPage.V2Packed.Page
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms

namespace Silmaril.Proofs.Formats.Parquet.DeltaPage.V2Packed

open Silmaril.Formats Silmaril.Formats.Parquet
open DeltaPage.V2Packed

variable {p : DeltaBinaryPacked.Physical} {l : DeltaPage.Limits} {layout : FlatColumn.Layout}
  {s : Bytes} {span : Footer.Span} {fs : List Page.Frame} {pages : List (List (Option p.Value))}

public theorem readChunk_wire {framing : Page.Limits}
    (framed : Page.HeaderWire.ChunkFrames framing s span fs)
    (slots : List.Forall₂ (FrameSlots p l layout s) fs pages) :
    Page.readChunk framing s span = .ok fs ∧
    (fs.map (FlatColumn.pageSlots ∘ Page.Frame.value)).sum = pages.flatten.length ∧
    List.Forall₂ (fun f xs => ∃ a, FlatColumn.pageParameters layout 0 f.value = some a ∧
      DeltaPage.decode (.signed p) a l (FlatColumn.frameBody s f) = .ok xs) fs pages := by
  refine ⟨Page.HeaderWire.readChunk_wire framed, ?_⟩
  clear framed
  induction slots with
  | nil => exact ⟨rfl, .nil⟩
  | cons first rest ih =>
    obtain ⟨count, decoded⟩ := decode_wire first
    exact ⟨by simp [count, ih.1], .cons decoded ih.2⟩

public theorem columnWire {snapshot : Snapshot.Checked} {name : String} {index : Nat} {limits : FlatColumn.Limits}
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
      index g pages.flatten := by
  obtain ⟨read, declared, _⟩ := readChunk_wire framed slots
  exact ⟨c, span, fs, pages, group, column, path, physical, count, codec, extent, read,
    declared.trans rows, slots, rfl, rows⟩

end Silmaril.Proofs.Formats.Parquet.DeltaPage.V2Packed
